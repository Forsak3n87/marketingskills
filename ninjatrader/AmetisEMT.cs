// =============================================================================
//  AmetisEMT — NinjaTrader 8 (anciennement AbsorptionExhaustion)
//  Détecte, à l'extrémité d'un mouvement, les bougies en ABSORPTION (gros effort
//  agressif sans résultat : des ordres passifs encaissent) et en EXHAUSTION
//  (l'agresseur s'essouffle : volume/delta qui se tarissent, print fin à
//  l'extrême, divergence CVD, climax suivi d'aucune continuation).
//
//  Deux moteurs, choisis automatiquement bougie par bougie :
//    • ORDER FLOW : footprint reconstruit tick par tick (OnMarketData, Last vs
//      Bid/Ask). En historique il faut cocher « Tick Replay » sur la série.
//    • OHLCV (repli) : lecture VSA effort/résultat quand le flux tick manque.
//
//  Signal évalué sur la bougie CLÔTURÉE (au premier tick de la suivante) :
//  pas de repaint. Plot « Signal » : ±1 absorption, ±2 exhaustion, ±3 climax
//  (+ = haussier / aux plus bas, − = baissier / aux plus hauts).
//  Voir ABSORPTION_EXHAUSTION_GUIDE.md pour la théorie et le réglage.
//
//  Ajouts :
//    • Affichage après cassure : un signal n'apparaît que lorsque la bougie
//      suivante casse la bougie signal (plus haut pour un achat, plus bas pour
//      une vente). En temps réel, il apparaît au tick de la cassure.
//    • EMA de l'unité de temps supérieure (9 périodes en 5 min par défaut),
//      tracée sur le graphique (plot « EMA HTF »).
//    • Analyse EMT (Exhaustion Mean Theory) : score /5 sur l'étiquette
//      A = accélération · E = bougie d'exhaustion · F = footprint (order flow)
//      D = distance à la moyenne + ratio risque/gain · S = sweep de liquidité.
// =============================================================================
#region Using declarations
using System;
using System.Collections.Generic;
using System.ComponentModel;
using System.ComponentModel.DataAnnotations;
using System.Linq;
using System.Windows;
using System.Windows.Media;
using System.Xml.Serialization;
using NinjaTrader.Cbi;
using NinjaTrader.Gui;
using NinjaTrader.Gui.Chart;
using NinjaTrader.Gui.Tools;
using NinjaTrader.Data;
using NinjaTrader.NinjaScript;
using NinjaTrader.NinjaScript.DrawingTools;
#endregion

namespace NinjaTrader.NinjaScript.Indicators
{
	// Filtre visuel : limite les marqueurs affichés (le plot Signal, lui, reste complet pour les stratégies)
	public enum AmetisDisplayFilter
	{
		Tout,
		DernieresSessions,
		DerniersSignaux
	}

	// Référence du volume / range « normal » : moyenne mobile, ou même heure des jours précédents
	public enum AmetisVolNorm
	{
		Auto,
		MoyenneMobile,
		MemeHeure
	}

	// Cassure qui valide un signal : mèche (le prix dépasse) ou clôture au-delà
	public enum AmetisBreakMode
	{
		Meche,
		Cloture
	}

	// Moyenne visée par le trade EMT
	public enum AmetisEmtTarget
	{
		EmaHTF,
		Vwap,
		PlusProche
	}

	// Prix d'entrée retenu pour le ratio risque/gain EMT
	public enum AmetisEmtEntry
	{
		Cassure,
		Cloture
	}

	public enum AmetisLabelStyle
	{
		Complet,
		Compact,
		Triangles,
		Aucun
	}

	public class AmetisEMT : Indicator
	{
		#region Types internes
		// Un signal dessiné : ses objets graphiques, pour pouvoir les effacer selon le filtre
		private class SigRec
		{
			public int    Bar;
			public int    Session;
			public List<string> Tags = new List<string>();
			public string ZoneTag;
		}

		// Footprint d'une bougie : prix (en ticks) -> [0] volume vendeur agressif (au bid), [1] acheteur agressif (à l'ask)
		private class BarFlow
		{
			public Dictionary<int, double[]> Levels = new Dictionary<int, double[]>();
			public double Buy, Sell, Neutral;
		}

		private class FlowStats
		{
			public bool   Valid;
			public double Total, Delta;
			public double LowZoneBid, LowZoneAsk, HighZoneBid, HighZoneAsk;
			public double LowPrint, HighPrint, AvgLevel;
			public int    LevelCount;
			public int    ZoneTicks;      // taille réelle de la zone d'extrême utilisée (ticks)
		}

		// Une ligne d'étiquette = un signal, avec son état de validation
		private class LabelLine
		{
			public int    Type;
			public string Full, Compact;
			public int    Status;
		}

		// Étiquette regroupant tous les signaux d'une même bougie (un côté)
		private class LabelInfo
		{
			public int  BarIdx;
			public bool Bull;
			public List<LabelLine> Lines = new List<LabelLine>();
		}

		// Signal en attente de validation par les bougies suivantes
		private class Pending
		{
			public int    Bar, Type, Key;
			public int    Start;              // 1re bougie qui peut casser (celle qui suit la bougie signal, ou la confirmation du climax)
			public bool   Bull;
			public double Trigger, Invalid;   // cassure = validé · clôture au-delà de l'extrême = invalidé
			public LabelLine Line;
			public SigRec Rec;
			public string Name;               // ex. « ABSORPTION haussière (bas) »
			public bool   HasZone;            // zone d'absorption à dessiner à la validation
			public double ZoneTop, ZoneBottom;
		}

		// Résultat de l'analyse EMT d'un signal
		private class EmtRes
		{
			public int    Score;
			public double RR, Target;
			public bool   SweepOk, RROk;
			public string Flags = "", Sweep = "";
		}

		private class Zone
		{
			public int    StartBar;
			public double Top, Bottom;
			public bool   Bull;
			public string Tag;
		}

		private const int TYPE_ABS = 1, TYPE_EXH = 2, TYPE_CLX = 3;
		private const int ST_PENDING = 0, ST_OK = 1, ST_FAIL = 2, ST_EXPIRED = 3;
		private const int DIV_MIN_SEP = 3;   // écart mini (bougies) entre deux creux pour la divergence CVD
		#endregion

		#region Variables
		private Dictionary<int, BarFlow> flows;
		private List<Zone>  zones;
		private Series<double> deltaS, cvdS, flowOk;
		private ATR  atrInd;
		private SMA  volSma;
		private MIN  minLow;
		private MAX  maxHigh;
		private SimpleFont labelFont, dashFont;

		private double lastTradePrice;
		private int    lastTradeDir;
		private int    warmup;
		private int[,] lastSignalBar;          // [type, dir(0=bull,1=bear)]
		private string lastSignalText = "—";
		private int    lastSignalBarIdx = -1;
		private int    flowBarsSeen, ohlcvBarsSeen;
		private List<SigRec> sigRecs;
		private Series<double> sessS;            // n° de session de chaque bougie
		private int    sessionCount;
		private Brush  zoneOutlineBull, zoneOutlineBear;
		private Dictionary<int, LabelInfo> labels;  // étiquette unique par bougie et par côté
		private Series<double> relVolS, relRngS;    // volume et range relatifs (1 = normal)
		private Dictionary<int, List<double>> slotVol, slotRng;  // historique par heure de la journée
		private bool   useSlots, lastRelFromSlot;
		private TimeZoneInfo srcTz, nyTz;

		// Filtre qualité
		private List<Pending> pendings;
		private int    nOk, nFail, nExp;
		private Brush[,] pendBrush;                 // couleur atténuée des signaux en attente
		private Series<double> sessHiB, sessLoB, vwapB, rthVwapB;   // niveaux AVANT la bougie
		private double curHi, curLo, prevHi, prevLo, prevClose, vwPV, vwV, rthPV, rthV;
		private bool   haveSess;
		private DateTime rthDate = DateTime.MinValue;
		private List<double> pivHi, pivLo;
		private Pending lastPending;                // dernier signal créé par Mark (pour y attacher sa zone)
		private SigRec  lastMarkedRec;

		// EMA unité de temps supérieure + EMT
		private EMA    emaHtf;
		private ATR    atrHtf;
		private Series<double> emaS, atr5S, emtS;   // EMA / ATR HTF connus à la clôture de chaque bougie, score EMT
		private string lastEmtText = "—";
		#endregion

		protected override void OnStateChange()
		{
			if (State == State.SetDefaults)
			{
				Description              = "AmetisEMT : Absorption & Exhaustion + EMT (order flow tick par tick, repli VSA OHLCV).";
				Name                     = "AmetisEMT";
				Calculate                = Calculate.OnEachTick;
				IsOverlay                = true;
				DisplayInDataBox         = true;
				DrawOnPricePanel         = true;
				PaintPriceMarkers        = false;
				IsAutoScale              = false;
				IsSuspendedWhileInactive = false;   // ne pas rater de ticks quand le graphe est en arrière-plan
				BarsRequiredToPlot       = 0;
				ScaleJustification       = ScaleJustification.Right;

				// 1. Contexte
				SwingLookback   = 20;
				MinMoveAtr      = 2.0;
				TolTicks        = 2;
				AtrPeriod       = 14;
				VolPeriod       = 20;
				MinFlowCoverage = 0.6;
				CooldownBars    = 5;
				VolNorm         = AmetisVolNorm.Auto;
				SlotDays        = 10;
				UseHoursFilter  = true;
				HoursStart      = 930;     // plage 1 : NY matin
				HoursEnd        = 1200;
				UseHours2       = true;    // plage 2 : session Asie
				Hours2Start     = 1800;
				Hours2End       = 0;       // 0 = minuit
				OhlcvExtraScore = 0;

				// 2. Absorption
				ExtremeTicks    = 4;
				ExtremeRangePct = 15;
				AbsZonePct      = 25;
				AbsImbalance    = 1.5;
				DeltaDivPct     = 10;
				AbsVolMult      = 1.3;
				AbsMaxRangeAtr  = 1.0;
				AbsCloseLoc     = 0.5;
				WickPct         = 0.4;
				MinAbsScore     = 3;

				// 3. Exhaustion
				ExhPrintRatio   = 0.3;
				ExhFadeRatio    = 0.5;
				ExhDryRatio     = 0.8;
				ExhNarrowAtr    = 0.7;
				ExhCloseLoc     = 0.5;
				MinExhScore     = 3;
				ShowClimax      = true;

				// 6. Filtre qualité
				RequireKeyLevel = true;
				LevelTolAtr     = 0.5;
				PivotStrength   = 10;
				ConfirmBars     = 1;       // la bougie suivante doit casser la bougie signal
				BreakMode       = AmetisBreakMode.Meche;
				ShowOnlyConfirmed = true;
				HideFailed      = true;
				OrderFlowOnly   = false;
				ClimaxVolMult   = 2.5;
				ClimaxRangeAtr  = 1.5;

				// 7. EMA unité de temps supérieure
				EmaShow         = true;
				EmaPeriod       = 9;
				EmaMinutes      = 5;
				EmaClosedBar    = true;

				// 8. EMT
				UseEmt          = true;
				AccelBars       = 10;
				AccelAtr        = 2.5;
				AccelVol        = 1.1;
				ExtAtrHtf       = 1.5;
				EmtTarget       = AmetisEmtTarget.EmaHTF;
				EmtEntry        = AmetisEmtEntry.Cassure;
				StopTicks       = 2;
				MinRR           = 3.0;
				EmtMinScore     = 0;
				EmtRequireSweep = false;
				EmtRequireRR    = false;

				// 4. Affichage
				LabelStyle       = AmetisLabelStyle.Complet;
				LabelBackOpacity = 60;
				MergeZones       = true;
				ShowZones        = true;
				ZoneMaxBars      = 120;
				MaxZones         = 6;
				ZoneOpacity      = 20;
				LabelOffsetTicks = 4;
				ShowDashboard    = true;
				EnableAlerts     = false;
				DisplayFilter    = AmetisDisplayFilter.DernieresSessions;
				SessionsToShow   = 1;
				MaxSignals       = 5;

				// 5. Couleurs
				AbsBullBrush = Brushes.DeepSkyBlue;
				AbsBearBrush = Brushes.Magenta;
				ExhBullBrush = Brushes.LimeGreen;
				ExhBearBrush = Brushes.OrangeRed;
				TextBrush    = Brushes.WhiteSmoke;

				AddPlot(new Stroke(Brushes.Transparent, 1), PlotStyle.Dot, "Signal");
				AddPlot(new Stroke(Brushes.Transparent, 1), PlotStyle.Dot, "Confirmed");
				AddPlot(new Stroke(Brushes.Gold, 2), PlotStyle.Line, "EMA HTF");   // Values[2] : n'altère pas les plots 0 et 1
			}
			else if (State == State.Configure)
			{
				// La détection se fait au 1er tick de la bougie suivante : OnEachTick est obligatoire.
				Calculate = Calculate.OnEachTick;
				// Série de l'unité de temps supérieure (BarsArray[1]) pour l'EMA et l'ATR HTF.
				// NB : si l'indicateur est appelé depuis une stratégie, celle-ci doit ajouter la même série.
				AddDataSeries(BarsPeriodType.Minute, EmaMinutes);
			}
			else if (State == State.DataLoaded)
			{
				flows   = new Dictionary<int, BarFlow>();
				zones   = new List<Zone>();
				deltaS  = new Series<double>(this, MaximumBarsLookBack.Infinite);
				cvdS    = new Series<double>(this, MaximumBarsLookBack.Infinite);
				flowOk  = new Series<double>(this, MaximumBarsLookBack.Infinite);
				sessS   = new Series<double>(this, MaximumBarsLookBack.Infinite);
				sigRecs = new List<SigRec>();
				labels = new Dictionary<int, LabelInfo>();
				sessionCount = 0;
				atrInd  = ATR(AtrPeriod);
				volSma  = SMA(Volume, VolPeriod);
				minLow  = MIN(Low, SwingLookback);
				maxHigh = MAX(High, SwingLookback);
				labelFont = new SimpleFont("Arial", 10) { Bold = true };
				zoneOutlineBull = MakeTransparent(AbsBullBrush, ZoneOpacity);
				zoneOutlineBear = MakeTransparent(AbsBearBrush, ZoneOpacity);
				dashFont  = new SimpleFont("Consolas", 11);
				lastSignalBar = new int[4, 2];
				for (int t = 0; t < 4; t++) { lastSignalBar[t, 0] = -10000; lastSignalBar[t, 1] = -10000; }
				warmup = Math.Max(Math.Max(VolPeriod, AtrPeriod), SwingLookback) + 6;

				relVolS = new Series<double>(this, MaximumBarsLookBack.Infinite);
				relRngS = new Series<double>(this, MaximumBarsLookBack.Infinite);
				slotVol = new Dictionary<int, List<double>>();
				slotRng = new Dictionary<int, List<double>>();
				bool intraday = BarsPeriod.BarsPeriodType == BarsPeriodType.Minute || BarsPeriod.BarsPeriodType == BarsPeriodType.Second;
				useSlots = VolNorm == AmetisVolNorm.MemeHeure || (VolNorm == AmetisVolNorm.Auto && intraday);

				// Fuseaux : heure du graphique (réglage NinjaTrader) -> heure de New York
				srcTz = Core.Globals.GeneralOptions.TimeZoneInfo ?? TimeZoneInfo.Local;
				try { nyTz = TimeZoneInfo.FindSystemTimeZoneById("Eastern Standard Time"); }
				catch { nyTz = srcTz; }

				pendings = new List<Pending>();
				emaHtf   = EMA(BarsArray[1], EmaPeriod);
				atrHtf   = ATR(BarsArray[1], AtrPeriod);
				emaS     = new Series<double>(this, MaximumBarsLookBack.Infinite);
				atr5S    = new Series<double>(this, MaximumBarsLookBack.Infinite);
				emtS     = new Series<double>(this, MaximumBarsLookBack.Infinite);
				pivHi    = new List<double>();
				pivLo    = new List<double>();
				sessHiB  = new Series<double>(this, MaximumBarsLookBack.Infinite);
				sessLoB  = new Series<double>(this, MaximumBarsLookBack.Infinite);
				vwapB    = new Series<double>(this, MaximumBarsLookBack.Infinite);
				rthVwapB = new Series<double>(this, MaximumBarsLookBack.Infinite);
				pendBrush = new Brush[4, 2];
				for (int t = 1; t <= 3; t++)
				{
					pendBrush[t, 0] = MakeTransparent(TypeBrush(t, true),  55);
					pendBrush[t, 1] = MakeTransparent(TypeBrush(t, false), 55);
				}
			}
		}

		#region Collecte du flux (footprint)
		protected override void OnMarketData(MarketDataEventArgs e)
		{
			// Footprint construit uniquement sur la série principale (la série HTF du même instrument
			// déclencherait sinon un 2e appel par trade et doublerait les volumes)
			if (BarsInProgress != 0 || e.MarketDataType != MarketDataType.Last || CurrentBar < 0 || flows == null)
				return;

			double vol = Instrument.MasterInstrument.InstrumentType == InstrumentType.CryptoCurrency
				? Core.Globals.ToCryptocurrencyVolume(e.Volume) : e.Volume;
			if (vol <= 0) return;

			// Agresseur : trade à l'ask = acheteur, au bid = vendeur ; entre les deux -> règle du tick
			int dir;
			if (e.Ask > 0 && e.Price >= e.Ask)       dir = 1;
			else if (e.Bid > 0 && e.Price <= e.Bid)  dir = -1;
			else if (e.Price > lastTradePrice)       dir = 1;
			else if (e.Price < lastTradePrice)       dir = -1;
			else                                     dir = lastTradeDir;
			lastTradePrice = e.Price;
			if (dir != 0) lastTradeDir = dir;

			// Le dictionnaire est indexé par numéro de bougie : l'ordre OnMarketData / OnBarUpdate
			// n'est pas garanti par NinjaTrader, ainsi l'erreur possible est d'un seul tick.
			BarFlow f;
			if (!flows.TryGetValue(CurrentBar, out f))
			{
				f = new BarFlow();
				flows[CurrentBar] = f;
			}

			int key = (int)Math.Round(e.Price / TickSize);
			double[] lv;
			if (!f.Levels.TryGetValue(key, out lv))
			{
				lv = new double[2];
				f.Levels[key] = lv;
			}
			if (dir > 0)      { lv[1] += vol; f.Buy  += vol; }
			else if (dir < 0) { lv[0] += vol; f.Sell += vol; }
			else              { lv[0] += vol / 2; lv[1] += vol / 2; f.Neutral += vol; }
		}

		private FlowStats GetStats(int barIdx, double barVolume)
		{
			FlowStats s = new FlowStats();
			BarFlow f;
			if (!flows.TryGetValue(barIdx, out f) || f.Levels.Count == 0)
				return s;

			s.Total      = f.Buy + f.Sell + f.Neutral;
			s.Delta      = f.Buy - f.Sell;
			s.LevelCount = f.Levels.Count;
			s.Valid      = s.LevelCount >= 3 && barVolume > 0 && s.Total >= MinFlowCoverage * barVolume;
			if (!s.Valid) return s;

			int lowKey  = f.Levels.Keys.Min();
			int highKey = f.Levels.Keys.Max();
			// Zone d'extrême adaptative : au moins ExtremeTicks, ou X % du range de la bougie (indispensable en 15-30 min)
			int zone    = Math.Max(Math.Max(1, ExtremeTicks), (int)Math.Ceiling((highKey - lowKey + 1) * ExtremeRangePct / 100.0));
			s.ZoneTicks = zone;

			foreach (KeyValuePair<int, double[]> kv in f.Levels)
			{
				if (kv.Key <= lowKey + zone - 1)  { s.LowZoneBid  += kv.Value[0]; s.LowZoneAsk  += kv.Value[1]; }
				if (kv.Key >= highKey - zone + 1) { s.HighZoneBid += kv.Value[0]; s.HighZoneAsk += kv.Value[1]; }
			}
			s.LowPrint  = f.Levels[lowKey][0]  + f.Levels[lowKey][1];
			s.HighPrint = f.Levels[highKey][0] + f.Levels[highKey][1];
			s.AvgLevel  = s.Total / s.LevelCount;
			return s;
		}
		#endregion

		protected override void OnBarUpdate()
		{
			// Toute la logique tourne sur la série principale ; la série HTF ne sert qu'à l'EMA / ATR
			if (BarsInProgress != 0)
				return;

			// EMA HTF « en cours » : suit le prix tick par tick
			if (EmaShow && !EmaClosedBar && CurrentBars[1] >= EmaPeriod)
				Values[2][0] = emaHtf[0];

			if (IsFirstTickOfBar)
				OnBarClosed();

			// Cassure en mèche : le signal est validé (et affiché) dès que le prix dépasse la bougie signal
			if (BreakMode == AmetisBreakMode.Meche && ConfirmBars > 0 && pendings != null && pendings.Count > 0 && CurrentBar >= warmup)
				CheckBreakLive();
		}

		// Appelé au 1er tick de chaque bougie : la bougie [1] vient de clôturer
		private void OnBarClosed()
		{
			// Numérotation des sessions (pour le filtre « dernières sessions »)
			if (CurrentBar == 0 || Bars.IsFirstBarOfSessionByIndex(CurrentBar))
				sessionCount++;
			sessS[0] = sessionCount;

			if (CurrentBar < 2)
				return;

			// Valeurs par défaut de la bougie qui s'ouvre (seront écrasées à sa clôture)
			Values[0][0] = 0;
			Values[1][0] = 0;
			deltaS[0]    = 0;
			flowOk[0]    = 0;
			cvdS[0]      = cvdS[1];
			relVolS[0]   = 0;
			relRngS[0]   = 0;
			emtS[0]      = 0;
			sessHiB[0] = 0; sessLoB[0] = 0; vwapB[0] = 0; rthVwapB[0] = 0;
			FinalizeRelative();
			UpdateLevels();
			UpdateHtf();

			// ---- Finalisation de la bougie qui vient de clôturer ([1]) ----
			FlowStats fs = GetStats(CurrentBar - 1, Volume[1]);
			flowOk[1] = fs.Valid ? 1 : 0;
			deltaS[1] = fs.Valid ? fs.Delta : 0;
			double prevCvd = Bars.IsFirstBarOfSessionByIndex(CurrentBar - 1) ? 0 : cvdS[2];
			cvdS[1] = prevCvd + deltaS[1];
			cvdS[0] = cvdS[1];
			if (fs.Valid) flowBarsSeen++; else ohlcvBarsSeen++;

			// Ménage : on ne garde que les footprints récents
			List<int> old = flows.Keys.Where(k => k < CurrentBar - 3).ToList();
			foreach (int k in old) flows.Remove(k);
			List<int> oldLbl = labels.Keys.Where(k => k / 2 < CurrentBar - (ConfirmBars + 10)).ToList();
			foreach (int k in oldLbl) labels.Remove(k);

			if (CurrentBar < warmup)
				return;

			CheckPendings();           // validation des signaux précédents par la bougie qui vient de clôturer
			Evaluate(1, true,  fs);    // aux plus bas d'un mouvement baissier
			Evaluate(1, false, fs);    // aux plus hauts d'un mouvement haussier
			if (ShowClimax)
			{
				EvaluateClimax(true);
				EvaluateClimax(false);
			}
			PruneSignals();
			if (ShowZones) UpdateZones();
			if (ShowDashboard) DrawDashboard(fs);
		}

		#region Volume / range relatifs et horaires
		// Volume et range de la bougie [1] rapportés à la normale.
		// En intraday : moyenne de la MÊME heure sur les N derniers jours (la nuit n'est plus comparée
		// à l'ouverture de New York). Repli sur moyenne mobile / ATR tant qu'il manque de l'historique.
		private void FinalizeRelative()
		{
			double v = Volume[1];
			double r = High[1] - Low[1];
			int slot = (int)Time[1].TimeOfDay.TotalMinutes;
			lastRelFromSlot = false;
			double rv = 0, rr = 0;

			List<double> lv, lr;
			if (useSlots && slotVol.TryGetValue(slot, out lv) && lv.Count >= 3 && slotRng.TryGetValue(slot, out lr))
			{
				double av = lv.Average(), ar = lr.Average();
				if (av > 0 && ar > 0)
				{
					rv = v / av;
					rr = r / ar;
					lastRelFromSlot = true;
				}
			}
			if (!lastRelFromSlot)
			{
				double sv  = volSma[2];
				double atr = atrInd[1];
				rv = sv  > 0 ? v / sv  : 0;
				rr = atr > 0 ? r / atr : 0;
			}
			relVolS[1] = rv;
			relRngS[1] = rr;

			if (useSlots)
			{
				if (!slotVol.TryGetValue(slot, out lv)) { lv = new List<double>(); slotVol[slot] = lv; }
				if (!slotRng.TryGetValue(slot, out lr)) { lr = new List<double>(); slotRng[slot] = lr; }
				lv.Add(v);
				lr.Add(r);
				while (lv.Count > SlotDays) lv.RemoveAt(0);
				while (lr.Count > SlotDays) lr.RemoveAt(0);
			}
		}

		// Filtre horaire en heure de New York, sur l'heure de CLÔTURE de la bougie
		private bool InSignalHours(int ba)
		{
			if (!UseHoursFilter) return true;
			DateTime ny = NyTime(ba);
			int hhmm = ny.Hour * 100 + ny.Minute;
			return InWindow(hhmm, HoursStart, HoursEnd) || (UseHours2 && InWindow(hhmm, Hours2Start, Hours2End));
		}

		private DateTime NyTime(int ba)
		{
			return TimeZoneInfo.ConvertTime(DateTime.SpecifyKind(Time[ba], DateTimeKind.Unspecified), srcTz, nyTz);
		}

		// Niveaux clés, mis à jour à la clôture de [1]. Les séries *B stockent la valeur AVANT la bougie,
		// pour qu'une bougie ne soit pas comparée à un niveau qu'elle a elle-même créé.
		private void UpdateLevels()
		{
			// Changement de session : la session écoulée devient « la veille » (PDH / PDL / PDC)
			if (Bars.IsFirstBarOfSessionByIndex(CurrentBar - 1) || !haveSess)
			{
				if (haveSess) { prevHi = curHi; prevLo = curLo; prevClose = Close[2]; }
				curHi = 0; curLo = 0; vwPV = 0; vwV = 0;
				haveSess = true;
			}
			sessHiB[1] = curHi;
			sessLoB[1] = curLo;
			vwapB[1]   = vwV > 0 ? vwPV / vwV : 0;

			// VWAP ancré à l'ouverture NY (9:30 ET), valable pendant la séance 9:30-16:00
			DateTime ny = NyTime(1);
			int hhmm = ny.Hour * 100 + ny.Minute;
			bool rth = hhmm > 930 && hhmm <= 1600;
			if (rth && ny.Date != rthDate) { rthPV = 0; rthV = 0; rthDate = ny.Date; }
			rthVwapB[1] = rth && rthV > 0 ? rthPV / rthV : 0;

			// Intégration de la bougie [1]
			curHi = curHi == 0 ? High[1] : Math.Max(curHi, High[1]);
			curLo = curLo == 0 ? Low[1]  : Math.Min(curLo, Low[1]);
			double tp = (High[1] + Low[1] + Close[1]) / 3;
			vwPV += tp * Volume[1];
			vwV  += Volume[1];
			if (rth) { rthPV += tp * Volume[1]; rthV += Volume[1]; }

			// Swings confirmés : plus haut / plus bas de 2×P+1 bougies, centré sur [1+P]
			int P = PivotStrength, c = 1 + P;
			if (CurrentBar > c + P + 1)
			{
				bool isH = true, isL = true;
				for (int k = 1; k <= 1 + 2 * P; k++)
				{
					if (k == c) continue;
					if (k < c) { if (High[k] >  High[c]) isH = false; if (Low[k] <  Low[c]) isL = false; }
					else       { if (High[k] >= High[c]) isH = false; if (Low[k] <= Low[c]) isL = false; }
				}
				if (isH) { pivHi.Add(High[c]); if (pivHi.Count > 30) pivHi.RemoveAt(0); }
				if (isL) { pivLo.Add(Low[c]);  if (pivLo.Count > 30) pivLo.RemoveAt(0); }
			}
		}

		// La bougie teste-t-elle un niveau clé ? (contact à ± tolérance, ou mèche au-delà et clôture revenue en deçà)
		private bool NearLevel(int ba, bool bull, out string name)
		{
			name = "";
			double tol = Math.Max(LevelTolAtr * atrInd[ba], TolTicks * TickSize);

			// 1) extrême de la session en cours (inclut le plus haut / bas overnight pour le matin NY)
			double sh = sessHiB[ba], sl = sessLoB[ba];
			if (bull  && sl > 0 && Low[ba]  <= sl + tol) { name = "bas session";  return true; }
			if (!bull && sh > 0 && High[ba] >= sh - tol) { name = "haut session"; return true; }

			// 2) niveaux de la veille, VWAP, swings
			if (Touches(ba, bull, prevHi, tol))      { name = "PDH";     return true; }
			if (Touches(ba, bull, prevLo, tol))      { name = "PDL";     return true; }
			if (Touches(ba, bull, prevClose, tol))   { name = "PDC";     return true; }
			if (Touches(ba, bull, rthVwapB[ba], tol)) { name = "VWAP NY"; return true; }
			if (Touches(ba, bull, vwapB[ba], tol))   { name = "VWAP";    return true; }
			foreach (double lv in pivLo) if (Touches(ba, bull, lv, tol)) { name = "swing"; return true; }
			foreach (double lv in pivHi) if (Touches(ba, bull, lv, tol)) { name = "swing"; return true; }
			return false;
		}

		private bool Touches(int ba, bool bull, double level, double tol)
		{
			if (level <= 0) return false;
			double ext = bull ? Low[ba] : High[ba];
			if (Math.Abs(ext - level) <= tol) return true;
			// balayage : mèche au-delà du niveau puis clôture revenue de l'autre côté
			return bull ? Low[ba] < level && Close[ba] > level
			            : High[ba] > level && Close[ba] < level;
		}

		// Bougie retenue si elle CLÔTURE après le début et au plus tard à la fin (fin < début = plage qui passe minuit)
		private static bool InWindow(int hhmm, int start, int end)
		{
			return start <= end
				? hhmm > start && hhmm <= end
				: hhmm > start || hhmm <= end;
		}
		#endregion

		#region EMA unité de temps supérieure
		// Index (barsAgo, série HTF) de la dernière bougie HTF CLÔTURÉE au plus tard à t (heures de clôture)
		private int HtfIndex(DateTime t)
		{
			if (CurrentBars[1] < EmaPeriod) return -1;
			int max = Math.Min(CurrentBars[1], 60);
			for (int k = 0; k <= max; k++)
				if (Times[1][k] <= t) return k;
			return -1;
		}

		// EMA / ATR HTF connus à la clôture de la bougie [1] : pas de valeur future, pas de repaint
		private void UpdateHtf()
		{
			emaS[0] = 0; atr5S[0] = 0;
			int k = HtfIndex(Time[1]);
			emaS[1]  = k >= 0 ? emaHtf[k] : 0;
			atr5S[1] = k >= 0 ? atrHtf[k] : 0;
			emaS[0]  = emaS[1];
			atr5S[0] = atr5S[1];
			if (EmaShow && EmaClosedBar && emaS[1] > 0)
			{
				Values[2][1] = emaS[1];
				Values[2][0] = emaS[1];     // prolonge la ligne sur la bougie en cours
			}
		}
		#endregion

		#region EMT (Exhaustion Mean Theory)
		// trigger = prix de cassure (entrée sur confirmation) · invalid = extrême testé (base du stop)
		private EmtRes EvalEmt(int ba, bool bull, int type, bool flowValid, double trigger, double invalid)
		{
			EmtRes r = new EmtRes();
			double atr = atrInd[ba];

			// 1. Accélération : mouvement rapide (N bougies) avec volume au-dessus de la normale
			bool p1 = false;
			int n = AccelBars;
			if (atr > 0 && ba + n <= CurrentBar)
			{
				double far = bull ? double.MinValue : double.MaxValue, vs = 0;
				for (int k = ba; k < ba + n; k++)
				{
					far = bull ? Math.Max(far, High[k]) : Math.Min(far, Low[k]);
					vs += relVolS[k];
				}
				double move = bull ? far - Low[ba] : High[ba] - far;
				p1 = move >= AccelAtr * atr && vs / n >= AccelVol;
			}

			// 2. Exhaustion : signal d'exhaustion / climax, ou mèche de rejet sur l'absorption
			double rng  = High[ba] - Low[ba];
			double wick = rng > 0 ? (bull ? Math.Min(Open[ba], Close[ba]) - Low[ba] : High[ba] - Math.Max(Open[ba], Close[ba])) / rng : 0;
			bool p2 = type != TYPE_ABS || wick >= WickPct;

			// 3. Confirmation footprint : uniquement si le signal vient du moteur order flow
			bool p3 = flowValid;

			// 4. Distance à la moyenne (en ATR de l'UT supérieure) + ratio risque/gain jusqu'à la moyenne
			double ema = emaS[ba], atrH = atr5S[ba];
			double ext = bull ? ema - Low[ba] : High[ba] - ema;
			bool extOk = ema > 0 && atrH > 0 && ext >= ExtAtrHtf * atrH;
			double entry = EmtEntry == AmetisEmtEntry.Cassure ? trigger : Close[ba];
			double stop  = bull ? invalid - StopTicks * TickSize : invalid + StopTicks * TickSize;
			double risk  = bull ? entry - stop : stop - entry;
			double vw    = rthVwapB[ba] > 0 ? rthVwapB[ba] : vwapB[ba];
			r.Target = PickTarget(bull, entry, ema, vw);
			if (risk > 0 && r.Target > 0)
				r.RR = (bull ? r.Target - entry : entry - r.Target) / risk;
			r.RROk = r.RR >= MinRR;
			bool p4 = extOk && r.RROk;

			// 5. Sweep de liquidité : extrême pris (bougie signal ou précédente) puis clôture revenue de l'autre côté
			string sw;
			r.SweepOk = Swept(ba, bull, out sw);
			r.Sweep   = sw;
			bool p5 = r.SweepOk;

			r.Score = (p1 ? 1 : 0) + (p2 ? 1 : 0) + (p3 ? 1 : 0) + (p4 ? 1 : 0) + (p5 ? 1 : 0);
			r.Flags = (p1 ? "A" : "-") + (p2 ? "E" : "-") + (p3 ? "F" : "-") + (p4 ? "D" : "-") + (p5 ? "S" : "-");
			return r;
		}

		// Moyenne visée, du bon côté de l'entrée (au-dessus pour un achat, en dessous pour une vente)
		private double PickTarget(bool bull, double entry, double ema, double vw)
		{
			bool emaOk = ema > 0 && (bull ? ema > entry : ema < entry);
			bool vwOk  = vw  > 0 && (bull ? vw  > entry : vw  < entry);
			if (EmtTarget == AmetisEmtTarget.EmaHTF) return emaOk ? ema : 0;
			if (EmtTarget == AmetisEmtTarget.Vwap)   return vwOk  ? vw  : 0;
			if (emaOk && vwOk) return Math.Abs(ema - entry) <= Math.Abs(vw - entry) ? ema : vw;
			return emaOk ? ema : vwOk ? vw : 0;
		}

		private bool Swept(int ba, bool bull, out string name)
		{
			name = "";
			if (ba + 1 > CurrentBar) return false;
			double ext = bull ? Math.Min(Low[ba], Low[ba + 1]) : Math.Max(High[ba], High[ba + 1]);
			double cl  = Close[ba];
			Func<double, bool> sweep = lv => lv > 0 && (bull ? ext < lv && cl > lv : ext > lv && cl < lv);

			if (sweep(bull ? sessLoB[ba + 1] : sessHiB[ba + 1])) { name = bull ? "bas session" : "haut session"; return true; }
			if (sweep(bull ? prevLo : prevHi))                   { name = bull ? "PDL" : "PDH"; return true; }
			foreach (double lv in bull ? pivLo : pivHi)
				if (sweep(lv)) { name = "swing"; return true; }
			return false;
		}

		private bool EmtPass(EmtRes r)
		{
			if (!UseEmt || r == null) return true;
			if (r.Score < EmtMinScore) return false;
			if (EmtRequireSweep && !r.SweepOk) return false;
			if (EmtRequireRR && !r.RROk) return false;
			return true;
		}

		private string EmtLabel(EmtRes r)
		{
			if (!UseEmt || r == null) return "";
			return " · EMT " + r.Score + "/5 " + r.Flags + (r.RR > 0 ? " " + r.RR.ToString("0.0") + "R" : "");
		}

		private void NoteEmt(int ba, EmtRes r)
		{
			if (!UseEmt || r == null) return;
			emtS[ba] = r.Score;
			lastEmtText = r.Score + "/5 " + r.Flags
				+ (r.RR > 0 ? " | " + r.RR.ToString("0.0") + "R vers " + Instrument.MasterInstrument.FormatPrice(r.Target) : " | pas de cible")
				+ (r.SweepOk ? " | sweep " + r.Sweep : "");
		}
		#endregion

		#region Contexte de mouvement
		// Mouvement baissier : la bougie teste le plus bas des N dernières ET le recul depuis le plus haut >= k × ATR
		private bool DownContext(int ba, double atr)
		{
			return Low[ba] <= minLow[ba + 1] + TolTicks * TickSize
				&& (maxHigh[ba] - Low[ba]) >= MinMoveAtr * atr;
		}

		private bool UpContext(int ba, double atr)
		{
			return High[ba] >= maxHigh[ba + 1] - TolTicks * TickSize
				&& (High[ba] - minLow[ba]) >= MinMoveAtr * atr;
		}

		// Divergence CVD : nouvel extrême de prix, mais le CVD ne confirme pas (même session)
		private bool CvdDivergence(int ba, bool bull)
		{
			int best = -1;
			double ext = bull ? double.MaxValue : double.MinValue;
			for (int k = ba + DIV_MIN_SEP; k <= ba + SwingLookback && k <= CurrentBar; k++)
			{
				if (flowOk[k] < 0.5) continue;
				if (bull ? Low[k] < ext : High[k] > ext)
				{
					ext  = bull ? Low[k] : High[k];
					best = k;
				}
			}
			if (best < 0) return false;
			for (int k = ba; k < best; k++)
				if (Bars.IsFirstBarOfSessionByIndex(CurrentBar - k)) return false;

			return bull
				? Low[ba]  < Low[best]  && cvdS[ba] > cvdS[best]
				: High[ba] > High[best] && cvdS[ba] < cvdS[best];
		}

		// 3 poussées successives dans le sens du mouvement avec volume décroissant
		private bool VolumeDrying(int ba, bool bull)
		{
			bool pushes = bull
				? Low[ba]  < Low[ba + 1]  && Low[ba + 1]  < Low[ba + 2]
				: High[ba] > High[ba + 1] && High[ba + 1] > High[ba + 2];
			return pushes && relVolS[ba] < relVolS[ba + 1] && relVolS[ba + 1] < relVolS[ba + 2];
		}
		#endregion

		#region Détection
		// Retourne true si une absorption a été marquée
		private bool Evaluate(int ba, bool bull, FlowStats fs)
		{
			double atr = atrInd[ba];
			double rng = High[ba] - Low[ba];
			if (atr <= 0 || rng <= 0) return false;

			if (!InSignalHours(ba)) return false;
			if (OrderFlowOnly && !fs.Valid) return false;
			bool ctx = bull ? DownContext(ba, atr) : UpContext(ba, atr);
			if (!ctx) return false;

			// Filtre qualité : le test doit se faire sur un niveau qui compte
			string lvl;
			bool atLevel = NearLevel(ba, bull, out lvl);
			if (RequireKeyLevel && !atLevel) return false;
			string at = atLevel ? " @" + lvl : "";

			double closeLoc    = (Close[ba] - Low[ba]) / rng;
			double closeLocDir = bull ? closeLoc : 1 - closeLoc;                 // 1 = clôture loin de l'extrême testé
			double wick        = bull ? (Math.Min(Open[ba], Close[ba]) - Low[ba]) / rng
			                          : (High[ba] - Math.Max(Open[ba], Close[ba])) / rng;
			double volRatio    = relVolS[ba];     // 1 = volume normal (même heure ou moyenne mobile)
			double rangeAtr    = relRngS[ba];     // 1 = range normal
			int    penalty     = fs.Valid ? 0 : OhlcvExtraScore;   // le mode OHLCV doit réunir plus de preuves
			bool   candleTurns = bull ? Close[ba] >= Open[ba] : Close[ba] <= Open[ba];
			int    barIdx      = CurrentBar - ba;
			int    dirIdx      = bull ? 0 : 1;

			// ---------------- ABSORPTION : effort élevé, résultat nul ----------------
			bool absCore = false; int absScore = 0;
			bool held     = closeLocDir >= AbsCloseLoc;
			bool highVol  = volRatio >= AbsVolMult;
			bool smallRes = rangeAtr <= AbsMaxRangeAtr;

			if (fs.Valid)
			{
				double zoneAgg  = bull ? fs.LowZoneBid : fs.HighZoneAsk;    // agresseurs qui poussent dans l'extrême
				double zoneOpp  = bull ? fs.LowZoneAsk : fs.HighZoneBid;
				double deltaAg  = bull ? -fs.Delta : fs.Delta;              // > 0 = delta dans le sens du mouvement
				bool effortZone = zoneAgg >= AbsZonePct / 100.0 * fs.Total && zoneAgg >= AbsImbalance * Math.Max(1.0, zoneOpp);
				bool deltaDiv   = deltaAg >= DeltaDivPct / 100.0 * fs.Total && candleTurns;
				absScore = (effortZone ? 1 : 0) + (deltaDiv ? 1 : 0) + (highVol ? 1 : 0) + (smallRes ? 1 : 0);
				absCore  = held && (effortZone || deltaDiv);
			}
			else
			{
				bool longWick = wick >= WickPct;
				bool strongCl = closeLocDir >= 0.66;
				absScore = (highVol ? 1 : 0) + (smallRes ? 1 : 0) + (longWick ? 1 : 0) + (strongCl ? 1 : 0);
				absCore  = held && highVol;
			}

			EmtRes absEmt = null;
			if (absCore && absScore >= Math.Min(4, MinAbsScore + penalty) && barIdx - lastSignalBar[TYPE_ABS, dirIdx] > CooldownBars
				&& EmtPass(absEmt = UseEmt ? EvalEmt(ba, bull, TYPE_ABS, fs.Valid, bull ? High[ba] : Low[ba], bull ? Low[ba] : High[ba]) : null))
			{
				lastSignalBar[TYPE_ABS, dirIdx] = barIdx;
				string txt = "ABS " + absScore + "/4" + (fs.Valid ? " Δ" + FormatVol(fs.Delta) : "") + at + EmtLabel(absEmt);
				NoteEmt(ba, absEmt);
				Mark(ba, TYPE_ABS, bull, txt, "A" + absScore + (absEmt != null ? "·" + absEmt.Score : ""), bull ? High[ba] : Low[ba], bull ? Low[ba] : High[ba]);
				if (ShowZones)
				{
					double bottom, top;
					if (bull)
					{
						bottom = Low[ba];
						top    = fs.Valid ? Math.Min(High[ba], Low[ba] + fs.ZoneTicks * TickSize) : Math.Min(Open[ba], Close[ba]);
					}
					else
					{
						top    = High[ba];
						bottom = fs.Valid ? Math.Max(Low[ba], High[ba] - fs.ZoneTicks * TickSize) : Math.Max(Open[ba], Close[ba]);
					}
					if (top - bottom < TickSize) { if (bull) top = bottom + TickSize; else bottom = top - TickSize; }
					if (DelayDisplay && lastPending != null)
					{
						// La zone n'apparaît qu'avec le signal, une fois la cassure faite
						lastPending.HasZone    = true;
						lastPending.ZoneTop    = top;
						lastPending.ZoneBottom = bottom;
					}
					else
						AddZone(barIdx, top, bottom, bull, lastMarkedRec);
				}
				return true;
			}

			// ---------------- EXHAUSTION : l'agresseur s'essouffle ----------------
			bool exhCore = false; int exhScore = 0;
			bool drySeq  = VolumeDrying(ba, bull);
			bool lowVol  = volRatio <= ExhDryRatio;
			bool offExt  = closeLocDir >= ExhCloseLoc;

			if (fs.Valid)
			{
				double extremePrint = bull ? fs.LowPrint : fs.HighPrint;
				bool thinPrint = extremePrint <= ExhPrintRatio * fs.AvgLevel;   // presque personne n'a traité l'extrême
				bool cvdDiv    = CvdDivergence(ba, bull);

				// Fade du delta : l'agression actuelle < ratio × la plus forte agression des N bougies précédentes
				double strongest = 0;
				for (int k = ba + 1; k <= ba + SwingLookback && k <= CurrentBar; k++)
				{
					if (flowOk[k] < 0.5) continue;
					double ag = bull ? -deltaS[k] : deltaS[k];
					if (ag > strongest) strongest = ag;
				}
				double deltaAg = bull ? -fs.Delta : fs.Delta;
				bool fade = strongest > 0 && deltaAg < ExhFadeRatio * strongest;

				exhScore = (thinPrint ? 1 : 0) + (cvdDiv ? 1 : 0) + (fade ? 1 : 0) + ((drySeq || lowVol) ? 1 : 0);
				// Un print fin seul est banal (les extrêmes sont toujours peu traités) : il faut la divergence CVD,
				// ou le print fin ET le fade du delta ensemble.
				exhCore  = offExt && (cvdDiv || (thinPrint && fade));
			}
			else
			{
				bool narrow   = rangeAtr <= ExhNarrowAtr;
				bool longWick = wick >= WickPct;
				exhScore = (lowVol ? 1 : 0) + (narrow ? 1 : 0) + (drySeq ? 1 : 0) + (longWick ? 1 : 0);
				exhCore  = offExt && (lowVol || drySeq);
			}

			EmtRes exhEmt = null;
			if (exhCore && exhScore >= Math.Min(4, MinExhScore + penalty) && barIdx - lastSignalBar[TYPE_EXH, dirIdx] > CooldownBars
				&& EmtPass(exhEmt = UseEmt ? EvalEmt(ba, bull, TYPE_EXH, fs.Valid, bull ? High[ba] : Low[ba], bull ? Low[ba] : High[ba]) : null))
			{
				lastSignalBar[TYPE_EXH, dirIdx] = barIdx;
				string txt = "EXH " + exhScore + "/4" + (fs.Valid ? " Δ" + FormatVol(fs.Delta) : "") + at + EmtLabel(exhEmt);
				NoteEmt(ba, exhEmt);
				Mark(ba, TYPE_EXH, bull, txt, "E" + exhScore + (exhEmt != null ? "·" + exhEmt.Score : ""), bull ? High[ba] : Low[ba], bull ? Low[ba] : High[ba]);
			}
			return false;
		}

		// Climax : volume extrême + range large à l'extrême du mouvement, confirmé par une bougie sans continuation.
		// Évalué sur [2], confirmé par [1].
		private void EvaluateClimax(bool bull)
		{
			const int c = 2;
			if (CurrentBar < warmup + 1) return;
			double atr = atrInd[c];
			double rng = High[c] - Low[c];
			if (atr <= 0 || rng <= 0) return;

			if (!InSignalHours(c)) return;
			if (OrderFlowOnly && flowOk[c] < 0.5) return;
			string lvl;
			bool atLevel = NearLevel(c, bull, out lvl);
			if (RequireKeyLevel && !atLevel) return;
			bool ctx = bull ? DownContext(c, atr) : UpContext(c, atr);
			double volRatio = relVolS[c];
			bool climax  = volRatio >= ClimaxVolMult && relRngS[c] >= ClimaxRangeAtr;
			bool confirm = bull ? Low[1] >= Low[c] && Close[1] > Close[c]
			                    : High[1] <= High[c] && Close[1] < Close[c];
			int barIdx = CurrentBar - c;
			int dirIdx = bull ? 0 : 1;

			if (!(ctx && climax && confirm && barIdx - lastSignalBar[TYPE_CLX, dirIdx] > CooldownBars))
				return;
			double trig = bull ? High[1] : Low[1], inv = bull ? Low[c] : High[c];
			EmtRes er = UseEmt ? EvalEmt(c, bull, TYPE_CLX, flowOk[c] > 0.5, trig, inv) : null;
			if (!EmtPass(er)) return;

			lastSignalBar[TYPE_CLX, dirIdx] = barIdx;
			NoteEmt(c, er);
			// Validation : cassure de la bougie de confirmation [1] ; invalidation : clôture au-delà de l'extrême du climax
			Mark(c, TYPE_CLX, bull, "CLX x" + volRatio.ToString("0.0") + (atLevel ? " @" + lvl : "") + EmtLabel(er), "C" + (er != null ? "·" + er.Score : ""),
				trig, inv);
		}
		#endregion

		#region Dessin
		private Brush TypeBrush(int type, bool bull)
		{
			return type == TYPE_ABS ? (bull ? AbsBullBrush : AbsBearBrush) : (bull ? ExhBullBrush : ExhBearBrush);
		}

		// text    = libellé complet sur une ligne (ex. "ABS 3/4 Δ -1.2k")
		// compact = libellé court (ex. "A3", "E2", "C")
		// trigger = prix dont la cassure en clôture VALIDE le signal
		// invalid = prix dont le franchissement en clôture INVALIDE le signal
		private void Mark(int ba, int type, bool bull, string text, string compact, double trigger, double invalid)
		{
			// Priorité : absorption > exhaustion > climax sur une même bougie
			double cur = Math.Abs(Values[0][ba]);
			if (cur == 0 || type < cur)
				Values[0][ba] = bull ? type : -type;

			Brush br = TypeBrush(type, bull);
			int barIdx = CurrentBar - ba;

			// UNE seule étiquette par bougie et par côté : si ABS et CLX tombent sur la même
			// bougie, la même étiquette est réécrite avec une ligne par signal.
			int key = barIdx * 2 + (bull ? 0 : 1);
			LabelInfo li;
			if (!labels.TryGetValue(key, out li))
			{
				li = new LabelInfo { BarIdx = barIdx, Bull = bull };
				labels[key] = li;
			}
			LabelLine line = new LabelLine { Type = type, Full = text, Compact = compact, Status = ConfirmBars > 0 ? ST_PENDING : ST_OK };
			li.Lines.Add(line);
			string tag = LabelTag(li);

			SigRec rec = null;
			if (DisplayFilter != AmetisDisplayFilter.Tout)
			{
				rec = new SigRec { Bar = barIdx, Session = (int)sessS[ba] };
				if (LabelStyle != AmetisLabelStyle.Aucun) { rec.Tags.Add(tag + "_m"); rec.Tags.Add(tag + "_t"); }
				sigRecs.Add(rec);
			}
			lastMarkedRec = rec;

			string name = (type == TYPE_ABS ? "ABSORPTION" : type == TYPE_EXH ? "EXHAUSTION" : "CLIMAX")
				+ (bull ? " haussière (bas)" : " baissière (haut)");
			lastPending = null;
			if (ConfirmBars > 0)
			{
				lastPending = new Pending { Bar = barIdx, Type = type, Key = key, Bull = bull, Trigger = trigger, Invalid = invalid, Line = line, Rec = rec, Name = name, Start = CurrentBar };
				pendings.Add(lastPending);
			}

			DrawLabel(li);

			// Affichage différé : rien n'est annoncé tant que la cassure n'a pas eu lieu (voir Validate)
			if (DelayDisplay)
				return;

			lastSignalText   = name + " " + text + (ConfirmBars > 0 ? " ?" : "");
			lastSignalBarIdx = barIdx;

			if (EnableAlerts && State == State.Realtime)
				Alert("AE_" + type + (bull ? "B" : "S"), Priority.Medium,
					Instrument.FullName + " " + name + (bull ? " ▲ " : " ▼ ") + text + (ConfirmBars > 0 ? " (en attente de validation)" : ""),
					NinjaTrader.Core.Globals.InstallDir + @"\sounds\Alert2.wav", 10, Brushes.Black, br);
		}

		private static string LabelTag(LabelInfo li)
		{
			return "AE_L" + (li.Bull ? "B" : "S") + "_" + li.BarIdx;
		}

		private static string StatusSuffix(int st)
		{
			return st == ST_PENDING ? " ?" : st == ST_OK ? " ✔" : st == ST_FAIL ? " ✘" : " –";
		}

		// Dessine (ou redessine) l'étiquette d'une bougie selon l'état de ses signaux :
		// en attente = couleur atténuée + « ? » · validé = couleur pleine + ✔ · invalidé = gris + ✘ · expiré = gris + –
		private void DrawLabel(LabelInfo li)
		{
			if (LabelStyle == AmetisLabelStyle.Aucun) return;
			string tag = LabelTag(li);
			int ba = CurrentBar - li.BarIdx;
			if (ba < 0) return;

			List<LabelLine> vis = li.Lines.Where(l => !(HideFailed && (l.Status == ST_FAIL || l.Status == ST_EXPIRED))
				&& !(DelayDisplay && l.Status == ST_PENDING)).ToList();
			if (vis.Count == 0)
			{
				RemoveDrawObject(tag + "_m");
				RemoveDrawObject(tag + "_t");
				return;
			}

			List<LabelLine> alive = vis.Where(l => l.Status == ST_PENDING || l.Status == ST_OK).ToList();
			Brush lbr;
			if (alive.Count == 0)
				lbr = Brushes.Gray;
			else
			{
				int best = alive.Min(l => l.Type);
				lbr = alive.Any(l => l.Status == ST_OK) ? TypeBrush(best, li.Bull) : pendBrush[best, li.Bull ? 0 : 1];
			}

			double off = LabelOffsetTicks * TickSize;
			double y = li.Bull ? Low[ba] - off : High[ba] + off;
			if (li.Bull) Draw.TriangleUp(this, tag + "_m", false, ba, y, lbr);
			else         Draw.TriangleDown(this, tag + "_m", false, ba, y, lbr);

			if (LabelStyle == AmetisLabelStyle.Triangles) return;
			bool full = LabelStyle == AmetisLabelStyle.Complet;
			string label = full
				? string.Join("\n", vis.Select(l => l.Full + StatusSuffix(l.Status)))
				: string.Join(" ", vis.Select(l => l.Compact + StatusSuffix(l.Status).Trim()));
			int lines = full ? vis.Count : 1;
			// Le texte est centré sur son point : on l'éloigne de la moitié de sa hauteur (~8 px par ligne)
			int pix = 12 + lines * 8;
			Draw.Text(this, tag + "_t", false, label, ba, y, li.Bull ? -pix : pix, lbr, labelFont,
				TextAlignment.Center, Brushes.Transparent, Brushes.Black, LabelBackOpacity);
		}

		// Validation par les bougies suivantes (évaluée sur la bougie [1] qui vient de clôturer) :
		//  ✔ clôture au-delà du déclencheur (haut de la bougie signal pour un achat)
		//  ✘ clôture au-delà de l'extrême testé (le niveau n'a pas tenu)
		//  – ni l'un ni l'autre après ConfirmBars bougies
		private void CheckPendings()
		{
			for (int i = pendings.Count - 1; i >= 0; i--)
			{
				Pending p = pendings[i];
				int since = (CurrentBar - 1) - p.Start + 1;   // n° de la bougie [1] depuis le signal (1 = la suivante)
				if (since < 1) continue;

				bool fail = p.Bull ? Close[1] < p.Invalid : Close[1] > p.Invalid;
				bool brk  = BreakMode == AmetisBreakMode.Meche
					? (p.Bull ? High[1] > p.Trigger : Low[1] < p.Trigger)
					: (p.Bull ? Close[1] > p.Trigger : Close[1] < p.Trigger);
				bool ok   = !fail && brk;
				int st;
				if (fail)                      st = ST_FAIL;
				else if (ok)                   st = ST_OK;
				else if (since >= ConfirmBars) st = ST_EXPIRED;
				else continue;

				pendings.RemoveAt(i);

				if (st == ST_OK)
				{
					Validate(p, 1);
					continue;
				}
				p.Line.Status = st;
				if (st == ST_FAIL)
				{
					nFail++;
					if (p.Type == TYPE_ABS) RemoveFailedZone(p);
				}
				else
					nExp++;

				LabelInfo li;
				if (labels.TryGetValue(p.Key, out li)) DrawLabel(li);
			}
		}

		// Cassure en mèche, tick par tick : la bougie [0] dépasse la bougie signal -> validation immédiate
		private void CheckBreakLive()
		{
			for (int i = pendings.Count - 1; i >= 0; i--)
			{
				Pending p = pendings[i];
				int since = CurrentBar - p.Start + 1;
				if (since < 1 || since > ConfirmBars) continue;
				if (!(p.Bull ? High[0] > p.Trigger : Low[0] < p.Trigger)) continue;
				pendings.RemoveAt(i);
				Validate(p, 0);
			}
		}

		// Signal validé sur la bougie « ba » : losange au prix de cassure, zone, étiquette, alerte
		private void Validate(Pending p, int ba)
		{
			p.Line.Status = ST_OK;
			nOk++;
			Values[1][ba] = p.Bull ? p.Type : -p.Type;
			// Losange au prix de cassure, sur la bougie qui valide = moment d'entrée « sur confirmation »
			string dtag = "AE_OK_" + p.Key + "_" + p.Type;
			Draw.Diamond(this, dtag, false, ba, p.Trigger, TypeBrush(p.Type, p.Bull));
			if (p.Rec != null) p.Rec.Tags.Add(dtag);
			if (p.HasZone && ShowZones)
				AddZone(p.Bar, p.ZoneTop, p.ZoneBottom, p.Bull, p.Rec);

			lastSignalText   = p.Name + " " + p.Line.Full + " ✔";
			lastSignalBarIdx = p.Bar;

			if (EnableAlerts && State == State.Realtime)
				Alert("AE_OK_" + p.Type + (p.Bull ? "B" : "S"), Priority.High,
					Instrument.FullName + " signal VALIDÉ " + (p.Bull ? "▲ " : "▼ ") + p.Line.Full,
					NinjaTrader.Core.Globals.InstallDir + @"\sounds\Alert1.wav", 10, Brushes.Black, TypeBrush(p.Type, p.Bull));

			LabelInfo li;
			if (labels.TryGetValue(p.Key, out li)) DrawLabel(li);
		}

		// Affichage différé actif : validation activée et option « seulement après cassure »
		private bool DelayDisplay
		{
			get { return ShowOnlyConfirmed && ConfirmBars > 0; }
		}

		// Une absorption invalidée n'a plus de niveau défendu : on retire sa zone (sauf zone fusionnée plus ancienne)
		private void RemoveFailedZone(Pending p)
		{
			string zt = "AE_Z" + (p.Bull ? "B" : "S") + "_" + p.Bar;
			zones.RemoveAll(z => z.Tag == zt);
			RemoveDrawObject(zt);
			if (p.Rec != null && p.Rec.ZoneTag == zt) p.Rec.ZoneTag = null;
		}

		private string ValidationStats()
		{
			int tot = nOk + nFail + nExp;
			return nOk + " ✔ / " + nFail + " ✘ / " + nExp + " –"
				+ (tot > 0 ? "  (" + (100 * nOk / tot) + " % validés)" : "");
		}

		private void AddZone(int startBar, double top, double bottom, bool bull, SigRec newRec)
		{
			// newRec = signal propriétaire de la zone (pour le filtre d'affichage), null si filtre « Tout »
			if (newRec != null && !sigRecs.Contains(newRec)) newRec = null;   // signal déjà retiré par le filtre

			// Une zone active du même côté chevauche déjà ce niveau : on l'élargit au lieu d'empiler un 2e rectangle.
			if (MergeZones)
			{
				foreach (Zone ex in zones)
				{
					if (ex.Bull != bull || bottom > ex.Top || top < ex.Bottom) continue;
					ex.Top    = Math.Max(ex.Top, top);
					ex.Bottom = Math.Min(ex.Bottom, bottom);
					if (newRec != null)
					{
						// La zone appartient désormais au signal le plus récent (pour le filtre d'affichage)
						foreach (SigRec r in sigRecs) if (r.ZoneTag == ex.Tag) r.ZoneTag = null;
						newRec.ZoneTag = ex.Tag;
					}
					return;
				}
			}

			Zone z = new Zone { StartBar = startBar, Top = top, Bottom = bottom, Bull = bull, Tag = "AE_Z" + (bull ? "B" : "S") + "_" + startBar };
			zones.Add(z);
			// La zone appartient au signal d'absorption qui vient d'être marqué
			if (newRec != null)
				newRec.ZoneTag = z.Tag;
			while (zones.Count > MaxZones)
			{
				Zone oldest = zones[0];
				DrawZone(oldest, 1);       // fige la plus ancienne à la bougie clôturée
				zones.RemoveAt(0);
			}
		}

		private void DrawZone(Zone z, int endBarsAgo)
		{
			int startBa = CurrentBar - z.StartBar;
			if (startBa < endBarsAgo) return;
			Brush fill    = z.Bull ? AbsBullBrush : AbsBearBrush;
			Brush outline = z.Bull ? zoneOutlineBull : zoneOutlineBear;   // contour aussi transparent que le fond
			Draw.Rectangle(this, z.Tag, false, startBa, z.Top, endBarsAgo, z.Bottom, outline, fill, ZoneOpacity);
		}

		// Filtre d'affichage : efface les marqueurs (et leurs zones) hors de la fenêtre choisie
		private static Brush MakeTransparent(Brush b, int opacityPct)
		{
			Brush c = b.Clone();
			c.Opacity = Math.Max(0, Math.Min(100, opacityPct)) / 100.0;
			c.Freeze();
			return c;
		}

		private void PruneSignals()
		{
			if (DisplayFilter == AmetisDisplayFilter.Tout || sigRecs.Count == 0)
				return;

			int minSession = sessionCount - SessionsToShow + 1;
			int keepFrom   = sigRecs.Count - MaxSignals;
			List<SigRec> keep = new List<SigRec>();

			for (int i = 0; i < sigRecs.Count; i++)
			{
				SigRec r = sigRecs[i];
				bool hide = DisplayFilter == AmetisDisplayFilter.DernieresSessions ? r.Session < minSession : i < keepFrom;
				if (!hide) { keep.Add(r); continue; }

				foreach (string t in r.Tags)
					RemoveDrawObject(t);
				foreach (Pending pd in pendings.Where(x => x.Rec == r).ToList())
				{
					labels.Remove(pd.Key);
					pendings.Remove(pd);
				}
				if (r.ZoneTag != null)
				{
					string zt = r.ZoneTag;
					RemoveDrawObject(zt);
					zones.RemoveAll(z => z.Tag == zt);
				}
			}
			sigRecs = keep;
		}

		// Zone d'absorption = niveau défendu. Prolongée jusqu'à une clôture au travers ou expiration.
		private void UpdateZones()
		{
			for (int i = zones.Count - 1; i >= 0; i--)
			{
				Zone z = zones[i];
				bool broken  = z.Bull ? Close[1] < z.Bottom : Close[1] > z.Top;
				bool expired = CurrentBar - z.StartBar > ZoneMaxBars;
				if (broken || expired)
				{
					DrawZone(z, 1);
					zones.RemoveAt(i);
				}
				else
					DrawZone(z, 0);
			}
		}

		private void DrawDashboard(FlowStats fs)
		{
			double volRatio = relVolS[1];
			string mode = fs.Valid
				? "ORDER FLOW (tick)"
				: (flowBarsSeen == 0 ? "OHLCV - activez Tick Replay" : "OHLCV (flux incomplet)");
			string ago = lastSignalBarIdx >= 0 ? " | il y a " + (CurrentBar - lastSignalBarIdx) + " b." : "";

			string txt = "AMETIS EMT\n"
				+ "Moteur      : " + mode + "\n"
				+ "Bougie clôt.: vol x" + volRatio.ToString("0.00") + (lastRelFromSlot ? " (même heure)" : " (moy. mobile)")
				+ (fs.Valid ? " | Δ " + FormatVol(fs.Delta) + " | CVD " + FormatVol(cvdS[1]) : "") + "\n"
				+ "Contexte    : " + (DownContext(1, atrInd[1]) ? "test des bas" : UpContext(1, atrInd[1]) ? "test des hauts" : "milieu de range")
				+ (UseHoursFilter && !InSignalHours(1) ? " | hors horaires" : "") + "\n"
				+ "Dernier     : " + lastSignalText + ago
				+ (ConfirmBars > 0 ? "\nValidation  : " + ValidationStats()
					+ " | cassure " + (BreakMode == AmetisBreakMode.Meche ? "mèche" : "clôture") + " en " + ConfirmBars + " b." : "")
				+ ((EmaShow || UseEmt) ? "\nEMA " + EmaPeriod + " (" + EmaMinutes + "m) : " + HtfText() : "")
				+ (UseEmt ? "\nEMT dernier : " + lastEmtText : "");

			Draw.TextFixed(this, "AE_dash", txt, TextPosition.TopRight, TextBrush, dashFont, Brushes.DimGray, Brushes.Black, 70);
		}

		private string HtfText()
		{
			if (emaS[1] <= 0) return "en attente de données " + EmaMinutes + " min";
			string s = Instrument.MasterInstrument.FormatPrice(emaS[1]);
			if (atr5S[1] > 0)
			{
				double d = (Close[1] - emaS[1]) / atr5S[1];
				s += " | prix à " + (d >= 0 ? "+" : "") + d.ToString("0.0") + " ATR " + EmaMinutes + "m";
			}
			return s;
		}

		private static string FormatVol(double v)
		{
			double a = Math.Abs(v);
			string s = a >= 1000000 ? (a / 1000000).ToString("0.0") + "M" : a >= 10000 ? (a / 1000).ToString("0.0") + "k" : a.ToString("0");
			return (v < 0 ? "-" : "+") + s;
		}
		#endregion

		#region Properties
		// ---- 1. Contexte ----
		[NinjaScriptProperty]
		[Range(5, 200)]
		[Display(Name = "Lookback mouvement (bougies)", Description = "Fenêtre pour définir le mouvement et l'extrême testé.", Order = 1, GroupName = "1. Contexte")]
		public int SwingLookback { get; set; }

		[Range(0, 20)]
		[Display(Name = "Amplitude mini du mouvement (× ATR)", Order = 2, GroupName = "1. Contexte")]
		public double MinMoveAtr { get; set; }

		[Range(0, 50)]
		[Display(Name = "Tolérance test de l'extrême (ticks)", Order = 3, GroupName = "1. Contexte")]
		public int TolTicks { get; set; }

		[Range(1, 500)]
		[Display(Name = "Période ATR", Order = 4, GroupName = "1. Contexte")]
		public int AtrPeriod { get; set; }

		[Range(1, 500)]
		[Display(Name = "Période volume moyen", Order = 5, GroupName = "1. Contexte")]
		public int VolPeriod { get; set; }

		[Range(0.1, 1.0)]
		[Display(Name = "Couverture mini du flux tick", Description = "Part du volume de la bougie qui doit être reconstruite tick par tick pour utiliser le moteur order flow.", Order = 6, GroupName = "1. Contexte")]
		public double MinFlowCoverage { get; set; }

		[Range(0, 100)]
		[Display(Name = "Pause entre signaux identiques (bougies)", Order = 7, GroupName = "1. Contexte")]
		public int CooldownBars { get; set; }

		[Display(Name = "Référence volume / range", Description = "Auto = même heure des jours précédents en intraday (minutes/secondes), moyenne mobile sinon.", Order = 8, GroupName = "1. Contexte")]
		public AmetisVolNorm VolNorm { get; set; }

		[Range(3, 60)]
		[Display(Name = "Jours pour la moyenne « même heure »", Order = 9, GroupName = "1. Contexte")]
		public int SlotDays { get; set; }

		[Display(Name = "Filtre horaire (heure de New York)", Order = 10, GroupName = "1. Contexte")]
		public bool UseHoursFilter { get; set; }

		[Range(0, 2359)]
		[Display(Name = "Plage 1 : début (HHMM, New York)", Description = "930 = 9:30 ET. Heure de clôture de la bougie.", Order = 11, GroupName = "1. Contexte")]
		public int HoursStart { get; set; }

		[Range(0, 2359)]
		[Display(Name = "Plage 1 : fin (HHMM, New York)", Order = 12, GroupName = "1. Contexte")]
		public int HoursEnd { get; set; }

		[Display(Name = "Plage 2 active", Order = 12, GroupName = "1. Contexte")]
		public bool UseHours2 { get; set; }

		[Range(0, 2359)]
		[Display(Name = "Plage 2 : début (HHMM, New York)", Description = "1800 = ouverture Globex / session Asie.", Order = 12, GroupName = "1. Contexte")]
		public int Hours2Start { get; set; }

		[Range(0, 2359)]
		[Display(Name = "Plage 2 : fin (HHMM, New York)", Description = "0 = minuit.", Order = 12, GroupName = "1. Contexte")]
		public int Hours2End { get; set; }

		[Range(0, 3)]
		[Display(Name = "Score supplémentaire exigé en mode OHLCV", Order = 13, GroupName = "1. Contexte")]
		public int OhlcvExtraScore { get; set; }

		// ---- 2. Absorption ----
		[NinjaScriptProperty]
		[Range(1, 50)]
		[Display(Name = "Zone d'extrême (ticks)", Description = "Nombre de niveaux de prix depuis le haut/bas de la bougie analysés comme 'extrême'.", Order = 1, GroupName = "2. Absorption")]
		public int ExtremeTicks { get; set; }

		[Range(0, 50)]
		[Display(Name = "Zone d'extrême mini (% du range de la bougie)", Description = "La zone fait au moins ce % du range : adapte l'analyse aux UT de 15-30 min.", Order = 1, GroupName = "2. Absorption")]
		public double ExtremeRangePct { get; set; }

		[Range(1, 100)]
		[Display(Name = "Volume agressif dans la zone (% bougie)", Order = 2, GroupName = "2. Absorption")]
		public double AbsZonePct { get; set; }

		[Range(1, 20)]
		[Display(Name = "Déséquilibre agresseur / opposé dans la zone", Order = 3, GroupName = "2. Absorption")]
		public double AbsImbalance { get; set; }

		[Range(1, 100)]
		[Display(Name = "Divergence delta : |Δ| mini (% volume)", Order = 4, GroupName = "2. Absorption")]
		public double DeltaDivPct { get; set; }

		[Range(0.5, 20)]
		[Display(Name = "Volume élevé (× normal)", Order = 5, GroupName = "2. Absorption")]
		public double AbsVolMult { get; set; }

		[Range(0.1, 10)]
		[Display(Name = "Range max (× normal) = 'pas de résultat'", Order = 6, GroupName = "2. Absorption")]
		public double AbsMaxRangeAtr { get; set; }

		[Range(0, 1)]
		[Display(Name = "Clôture mini loin de l'extrême (0-1)", Order = 7, GroupName = "2. Absorption")]
		public double AbsCloseLoc { get; set; }

		[Range(0, 1)]
		[Display(Name = "Mèche de rejet mini (% range, mode OHLCV)", Order = 8, GroupName = "2. Absorption")]
		public double WickPct { get; set; }

		[NinjaScriptProperty]
		[Range(1, 4)]
		[Display(Name = "Score mini absorption (/4)", Order = 9, GroupName = "2. Absorption")]
		public int MinAbsScore { get; set; }

		// ---- 3. Exhaustion ----
		[Range(0, 5)]
		[Display(Name = "Print fin à l'extrême (× volume moyen par niveau)", Order = 1, GroupName = "3. Exhaustion")]
		public double ExhPrintRatio { get; set; }

		[Range(0, 1)]
		[Display(Name = "Fade du delta (× plus forte agression récente)", Order = 2, GroupName = "3. Exhaustion")]
		public double ExhFadeRatio { get; set; }

		[Range(0, 5)]
		[Display(Name = "Volume tari (× normal)", Order = 3, GroupName = "3. Exhaustion")]
		public double ExhDryRatio { get; set; }

		[Range(0, 5)]
		[Display(Name = "Range étroit (× normal, mode OHLCV)", Order = 4, GroupName = "3. Exhaustion")]
		public double ExhNarrowAtr { get; set; }

		[Range(0, 1)]
		[Display(Name = "Clôture mini loin de l'extrême (0-1)", Order = 5, GroupName = "3. Exhaustion")]
		public double ExhCloseLoc { get; set; }

		[NinjaScriptProperty]
		[Range(1, 4)]
		[Display(Name = "Score mini exhaustion (/4)", Order = 6, GroupName = "3. Exhaustion")]
		public int MinExhScore { get; set; }

		[Display(Name = "Détecter les climax", Order = 7, GroupName = "3. Exhaustion")]
		public bool ShowClimax { get; set; }

		[Range(1, 20)]
		[Display(Name = "Climax : volume (× normal)", Order = 8, GroupName = "3. Exhaustion")]
		public double ClimaxVolMult { get; set; }

		[Range(0.5, 10)]
		[Display(Name = "Climax : range (× normal)", Order = 9, GroupName = "3. Exhaustion")]
		public double ClimaxRangeAtr { get; set; }

		// ---- 4. Affichage ----
		[Display(Name = "Filtre d'affichage", Description = "Tout = tout l'historique · DernieresSessions = N dernières sessions · DerniersSignaux = N derniers signaux. Le plot Signal reste complet.", Order = -3, GroupName = "4. Affichage")]
		public AmetisDisplayFilter DisplayFilter { get; set; }

		[Range(1, 100)]
		[Display(Name = "Sessions affichées (1 = aujourd'hui, 2 = + veille)", Order = -2, GroupName = "4. Affichage")]
		public int SessionsToShow { get; set; }

		[Range(1, 500)]
		[Display(Name = "Derniers signaux affichés", Order = -1, GroupName = "4. Affichage")]
		public int MaxSignals { get; set; }

		[Display(Name = "Style d'étiquette", Description = "Complet = 'ABS 3/4 Δ-1.2k' · Compact = 'A3', 'E2', 'C' · Triangles = marqueur seul · Aucun.", Order = 0, GroupName = "4. Affichage")]
		public AmetisLabelStyle LabelStyle { get; set; }

		[Range(0, 100)]
		[Display(Name = "Fond des étiquettes (opacité %)", Order = 1, GroupName = "4. Affichage")]
		public int LabelBackOpacity { get; set; }

		[Display(Name = "Zones d'absorption", Order = 2, GroupName = "4. Affichage")]
		public bool ShowZones { get; set; }

		[Display(Name = "Fusionner les zones qui se chevauchent", Order = 2, GroupName = "4. Affichage")]
		public bool MergeZones { get; set; }

		[Range(5, 2000)]
		[Display(Name = "Durée max d'une zone (bougies)", Order = 3, GroupName = "4. Affichage")]
		public int ZoneMaxBars { get; set; }

		[Range(1, 100)]
		[Display(Name = "Zones actives max", Order = 4, GroupName = "4. Affichage")]
		public int MaxZones { get; set; }

		[Range(0, 100)]
		[Display(Name = "Opacité des zones (%) — 20 = 80 % de transparence", Description = "S applique au fond ET au contour des zones.", Order = 5, GroupName = "4. Affichage")]
		public int ZoneOpacity { get; set; }

		[Range(0, 100)]
		[Display(Name = "Décalage des marqueurs (ticks)", Order = 6, GroupName = "4. Affichage")]
		public int LabelOffsetTicks { get; set; }

		[Display(Name = "Tableau de bord", Order = 7, GroupName = "4. Affichage")]
		public bool ShowDashboard { get; set; }

		[Display(Name = "Alertes (temps réel)", Order = 8, GroupName = "4. Affichage")]
		public bool EnableAlerts { get; set; }

		// ---- 6. Filtre qualité ----
		[Display(Name = "Exiger un niveau clé", Description = "Le signal n'est retenu que s'il teste un niveau : haut/bas de session, PDH/PDL/PDC, VWAP (session ou NY), swing confirmé.", Order = 1, GroupName = "6. Filtre qualité")]
		public bool RequireKeyLevel { get; set; }

		[Range(0, 5)]
		[Display(Name = "Tolérance autour du niveau (× ATR)", Order = 2, GroupName = "6. Filtre qualité")]
		public double LevelTolAtr { get; set; }

		[Range(2, 50)]
		[Display(Name = "Force des swings (bougies de chaque côté)", Order = 3, GroupName = "6. Filtre qualité")]
		public int PivotStrength { get; set; }

		[Range(0, 20)]
		[Display(Name = "Validation : bougies max (0 = désactivée)", Description = "Validé ✔ si la bougie signal est cassée dans ce délai (1 = la bougie suivante) ; invalidé ✘ si une clôture dépasse l'extrême testé.", Order = 4, GroupName = "6. Filtre qualité")]
		public int ConfirmBars { get; set; }

		[Display(Name = "Cassure : mèche ou clôture", Description = "Mèche = le prix dépasse le haut (achat) / bas (vente) de la bougie signal, validation au tick près. Clôture = il faut clôturer au-delà.", Order = 4, GroupName = "6. Filtre qualité")]
		public AmetisBreakMode BreakMode { get; set; }

		[Display(Name = "Afficher seulement après cassure", Description = "Le signal (étiquette, zone, alerte) n'apparaît qu'une fois la bougie signal cassée. Désactivé : affiché tout de suite avec « ? ».", Order = 4, GroupName = "6. Filtre qualité")]
		public bool ShowOnlyConfirmed { get; set; }

		[Display(Name = "Masquer les signaux invalidés / expirés", Order = 5, GroupName = "6. Filtre qualité")]
		public bool HideFailed { get; set; }

		[Display(Name = "Signaux order flow uniquement", Description = "Ignore les signaux du mode OHLCV (sans Tick Replay).", Order = 6, GroupName = "6. Filtre qualité")]
		public bool OrderFlowOnly { get; set; }

		// ---- 7. EMA unité de temps supérieure ----
		[Display(Name = "Afficher l'EMA", Description = "Couleur et épaisseur : section Plots, ligne « EMA HTF ».", Order = 1, GroupName = "7. EMA unité de temps supérieure")]
		public bool EmaShow { get; set; }

		[Range(1, 500)]
		[Display(Name = "Période EMA", Order = 2, GroupName = "7. EMA unité de temps supérieure")]
		public int EmaPeriod { get; set; }

		[Range(1, 240)]
		[Display(Name = "Unité de temps de l'EMA (minutes)", Description = "Série chargée en plus du graphique. Après changement, retirer puis remettre l'indicateur.", Order = 3, GroupName = "7. EMA unité de temps supérieure")]
		public int EmaMinutes { get; set; }

		[Display(Name = "Basée sur la bougie HTF clôturée", Description = "Oui = la ligne ne change qu'à la clôture de chaque bougie 5 min (pas de repaint). Non = suit le prix en temps réel.", Order = 4, GroupName = "7. EMA unité de temps supérieure")]
		public bool EmaClosedBar { get; set; }

		// ---- 8. EMT ----
		[Display(Name = "Analyse EMT (score /5 sur l'étiquette)", Description = "A accélération · E exhaustion · F footprint · D distance à la moyenne + R:R · S sweep de liquidité.", Order = 1, GroupName = "8. EMT")]
		public bool UseEmt { get; set; }

		[Range(2, 100)]
		[Display(Name = "A : fenêtre d'accélération (bougies)", Order = 2, GroupName = "8. EMT")]
		public int AccelBars { get; set; }

		[Range(0, 20)]
		[Display(Name = "A : mouvement mini dans la fenêtre (× ATR)", Order = 3, GroupName = "8. EMT")]
		public double AccelAtr { get; set; }

		[Range(0, 10)]
		[Display(Name = "A : volume moyen mini (× normal)", Order = 4, GroupName = "8. EMT")]
		public double AccelVol { get; set; }

		[Range(0, 20)]
		[Display(Name = "D : extension mini vs EMA (× ATR de l'UT supérieure)", Order = 5, GroupName = "8. EMT")]
		public double ExtAtrHtf { get; set; }

		[Display(Name = "D : cible (moyenne)", Description = "EmaHTF = EMA de l'unité de temps supérieure · Vwap = VWAP NY (sinon VWAP session) · PlusProche = la plus proche des deux.", Order = 6, GroupName = "8. EMT")]
		public AmetisEmtTarget EmtTarget { get; set; }

		[Display(Name = "D : entrée pour le R:R", Description = "Cassure = prix de cassure de la bougie signal (losange) · Cloture = clôture de la bougie signal.", Order = 7, GroupName = "8. EMT")]
		public AmetisEmtEntry EmtEntry { get; set; }

		[Range(0, 100)]
		[Display(Name = "D : stop au-delà de l'extrême (ticks)", Order = 8, GroupName = "8. EMT")]
		public int StopTicks { get; set; }

		[Range(0.5, 20)]
		[Display(Name = "D : R:R mini jusqu'à la moyenne", Order = 9, GroupName = "8. EMT")]
		public double MinRR { get; set; }

		[Range(0, 5)]
		[Display(Name = "Filtre : score EMT mini (0 = affichage seul)", Order = 10, GroupName = "8. EMT")]
		public int EmtMinScore { get; set; }

		[Display(Name = "Filtre : sweep de liquidité obligatoire", Order = 11, GroupName = "8. EMT")]
		public bool EmtRequireSweep { get; set; }

		[Display(Name = "Filtre : R:R mini obligatoire", Order = 12, GroupName = "8. EMT")]
		public bool EmtRequireRR { get; set; }

		// ---- 5. Couleurs ----
		[XmlIgnore]
		[Display(Name = "Absorption haussière", Order = 1, GroupName = "5. Couleurs")]
		public Brush AbsBullBrush { get; set; }
		[Browsable(false)]
		public string AbsBullBrushSerializable { get { return Serialize.BrushToString(AbsBullBrush); } set { AbsBullBrush = Serialize.StringToBrush(value); } }

		[XmlIgnore]
		[Display(Name = "Absorption baissière", Order = 2, GroupName = "5. Couleurs")]
		public Brush AbsBearBrush { get; set; }
		[Browsable(false)]
		public string AbsBearBrushSerializable { get { return Serialize.BrushToString(AbsBearBrush); } set { AbsBearBrush = Serialize.StringToBrush(value); } }

		[XmlIgnore]
		[Display(Name = "Exhaustion / climax haussier", Order = 3, GroupName = "5. Couleurs")]
		public Brush ExhBullBrush { get; set; }
		[Browsable(false)]
		public string ExhBullBrushSerializable { get { return Serialize.BrushToString(ExhBullBrush); } set { ExhBullBrush = Serialize.StringToBrush(value); } }

		[XmlIgnore]
		[Display(Name = "Exhaustion / climax baissier", Order = 4, GroupName = "5. Couleurs")]
		public Brush ExhBearBrush { get; set; }
		[Browsable(false)]
		public string ExhBearBrushSerializable { get { return Serialize.BrushToString(ExhBearBrush); } set { ExhBearBrush = Serialize.StringToBrush(value); } }

		[XmlIgnore]
		[Display(Name = "Texte tableau de bord", Order = 5, GroupName = "5. Couleurs")]
		public Brush TextBrush { get; set; }
		[Browsable(false)]
		public string TextBrushSerializable { get { return Serialize.BrushToString(TextBrush); } set { TextBrush = Serialize.StringToBrush(value); } }

		// ---- Sorties pour stratégies / Market Analyzer ----
		[Browsable(false)]
		[XmlIgnore]
		public Series<double> Signal { get { return Values[0]; } }

		// ±type sur la bougie où le signal est VALIDÉ (cassure de la bougie signal)
		[Browsable(false)]
		[XmlIgnore]
		public Series<double> Confirmed { get { return Values[1]; } }

		[Browsable(false)]
		[XmlIgnore]
		public Series<double> BarDelta { get { Update(); return deltaS; } }

		[Browsable(false)]
		[XmlIgnore]
		public Series<double> Cvd { get { Update(); return cvdS; } }

		// Score EMT (0-5) sur la bougie signal, 0 ailleurs
		[Browsable(false)]
		[XmlIgnore]
		public Series<double> EmtScore { get { Update(); return emtS; } }

		[Browsable(false)]
		[XmlIgnore]
		public Series<double> EmaHtfValue { get { Update(); return emaS; } }
		#endregion
	}
}

#region NinjaScript generated code. Neither change nor remove.

namespace NinjaTrader.NinjaScript.Indicators
{
	public partial class Indicator : NinjaTrader.Gui.NinjaScript.IndicatorRenderBase
	{
		private AmetisEMT[] cacheAmetisEMT;
		public AmetisEMT AmetisEMT(int swingLookback, int extremeTicks, int minAbsScore, int minExhScore)
		{
			return AmetisEMT(Input, swingLookback, extremeTicks, minAbsScore, minExhScore);
		}

		public AmetisEMT AmetisEMT(ISeries<double> input, int swingLookback, int extremeTicks, int minAbsScore, int minExhScore)
		{
			if (cacheAmetisEMT != null)
				for (int idx = 0; idx < cacheAmetisEMT.Length; idx++)
					if (cacheAmetisEMT[idx] != null && cacheAmetisEMT[idx].SwingLookback == swingLookback && cacheAmetisEMT[idx].ExtremeTicks == extremeTicks && cacheAmetisEMT[idx].MinAbsScore == minAbsScore && cacheAmetisEMT[idx].MinExhScore == minExhScore && cacheAmetisEMT[idx].EqualsInput(input))
						return cacheAmetisEMT[idx];
			return CacheIndicator<AmetisEMT>(new AmetisEMT(){ SwingLookback = swingLookback, ExtremeTicks = extremeTicks, MinAbsScore = minAbsScore, MinExhScore = minExhScore }, input, ref cacheAmetisEMT);
		}
	}
}

namespace NinjaTrader.NinjaScript.MarketAnalyzerColumns
{
	public partial class MarketAnalyzerColumn : MarketAnalyzerColumnBase
	{
		public Indicators.AmetisEMT AmetisEMT(int swingLookback, int extremeTicks, int minAbsScore, int minExhScore)
		{
			return indicator.AmetisEMT(Input, swingLookback, extremeTicks, minAbsScore, minExhScore);
		}

		public Indicators.AmetisEMT AmetisEMT(ISeries<double> input , int swingLookback, int extremeTicks, int minAbsScore, int minExhScore)
		{
			return indicator.AmetisEMT(input, swingLookback, extremeTicks, minAbsScore, minExhScore);
		}
	}
}

namespace NinjaTrader.NinjaScript.Strategies
{
	public partial class Strategy : NinjaTrader.Gui.NinjaScript.StrategyRenderBase
	{
		public Indicators.AmetisEMT AmetisEMT(int swingLookback, int extremeTicks, int minAbsScore, int minExhScore)
		{
			return indicator.AmetisEMT(Input, swingLookback, extremeTicks, minAbsScore, minExhScore);
		}

		public Indicators.AmetisEMT AmetisEMT(ISeries<double> input , int swingLookback, int extremeTicks, int minAbsScore, int minExhScore)
		{
			return indicator.AmetisEMT(input, swingLookback, extremeTicks, minAbsScore, minExhScore);
		}
	}
}

#endregion
