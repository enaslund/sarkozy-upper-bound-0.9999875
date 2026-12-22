module

public import Supplement.SelectedUpperRootHistoricalWindowLower
public import Supplement.SelectedUpperRootHistoricalExposureVerified
public import Supplement.SelectedUpperRootHistoricalDegreeAveraging
public import Supplement.SelectedUpperRootHistoricalDegreeSchur
public import Supplement.SelectedUpperRootHistoricalMidpointLower
public import Supplement.SelectedUpperRootHistoricalLowSchur
public import Supplement.SelectedUpperRootHistoricalSchur
public import Supplement.SelectedUpperFEPositive
public import Supplement.SelectedUpperRowPrimeResidual

/-! The original historical spans replace both physical full-operator tests
at every published high start for the upper sign. The lower sign is proved on all chamber bands.
On the three initial layer intervals, a ten-step exposure estimate proves the required one-site completion variances. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid

open Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.Spectral Sarkozy.UpperCapsPaper Sarkozy.BlockAdapter
  Sarkozy.BlockInputs Sarkozy.PartV Sarkozy.FiveType.TwoCoord
open scoped InnerProductSpace

def NegativeForm (c : Cut) (p : ℕ) [Fact p.Prime] (g : ℚ) : Prop :=
  ∀ (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : Space c p),
    -((g:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ

def LayerGap (p : ℕ) : Prop :=
  (2^53 ≤ p ∧ p < MidpointBounds.start .layer .s53) ∨
  (2^54 ≤ p ∧ p < MidpointBounds.start .layer .s54) ∨
  (2^55 ≤ p ∧ p < MidpointBounds.start .layer .s55)

def BelowLayer : Prop := ∀ (k : Fin 310) (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1 ≤ p →
  p<(bandOf k).2 → LayerGap p → NegativeForm .layer p (params k .layer).g

private def midpoint (i : Window.I) : Sarkozy.HistoricalHigh.Midpoint.Stage :=
  (#v[Sarkozy.HistoricalHigh.Midpoint.Stage.s53,.s53,.s54,.s55]).get i

private def earlyStart (c : Cut) (i : Window.I) : ℕ :=
  if i=0 then Window.start c 0 else MidpointBounds.start c (midpoint i)

private def windowEnd (i : Window.I) : ℕ := 2^(53+i.val)

private theorem choose_window {p : ℕ} (h52 : 2^52≤p) (h56 : p<2^56) :
    ∃ i : Window.I, floor (Window.stage i) ≤ p ∧ p < windowEnd i := by
  by_cases h55 : 2^55≤p
  · exact ⟨3,h55,h56⟩
  by_cases h54 : 2^54≤p
  · exact ⟨2,h54,lt_of_not_ge h55⟩
  by_cases h53 : 2^53≤p
  · exact ⟨1,h53,lt_of_not_ge h54⟩
  · exact ⟨0,h52,lt_of_not_ge h53⟩

private theorem chamber_floor (i : Window.I) : earlyStart .chamber i = floor (Window.stage i) := by
  have h : ∀ j : Window.I,earlyStart .chamber j=floor (Window.stage j) := by decide +kernel
  exact h i

private theorem layer_gap (i : Window.I) {p : ℕ} (hs : floor (Window.stage i)≤p)
    (hu : p<earlyStart .layer i) : LayerGap p := by
  fin_cases i <;> norm_num [earlyStart,midpoint,LayerGap,Window.start,Window.offset,Window.stage,floor,bits,
    MidpointBounds.start,MidpointBounds.shift,Sarkozy.HistoricalHigh.Midpoint.floor] at * <;> omega

private theorem window_root_prices (i : Window.I) :
    ∀ j : Fin 9, (highRow j).anchor < (windowEnd i:ℚ) → Window.g .chamber i ≤ (highRow j).g := by
  have h : ∀ a : Window.I, ∀ j : Fin 9,
      (highRow j).anchor < (windowEnd a:ℚ) → Window.g .chamber a ≤ (highRow j).g := by decide +kernel
  exact h i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 40000 in
private theorem window_layer_prices (i : Window.I) :
    ∀ k : Fin 310, 2^52≤(bandOf k).1 → (bandOf k).1 < windowEnd i →
      Window.g .layer i ≤ (params k .layer).g := by
  have h : ∀ a : Window.I, ∀ k : Fin 310, 2^52≤(bandOf k).1 → (bandOf k).1 < windowEnd a →
      Window.g .layer a ≤ (params k .layer).g := by decide +kernel
  exact h i

private theorem window_lower (c : Cut) (i : Window.I) {p : ℕ} [Fact p.Prime]
    (hp : earlyStart c i ≤ p) (paid : Paid c) (hp3 : p%4=3)
    (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle) {g : ℚ} (hg : Window.g c i ≤ g) :
    NegativeForm c p g := by
  intro hne v
  have hrow : -((Window.g c i:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ := by
    by_cases hi : i=0
    · subst i
      exact Window.lower c 0 (by simpa only [earlyStart,ite_true] using hp) paid hp3 w m f hne v
    · have hx : MidpointBounds.idx (midpoint i) = i := (show ∀ j : Window.I,j≠0 → MidpointBounds.idx (midpoint j)=j by decide +kernel) i hi
      have hh := MidpointBounds.lower c (midpoint i) (by simpa only [earlyStart,hi,ite_false] using hp) paid hp3 w m f hne v
      simpa only [MidpointBounds.g,hx,Sarkozy.SpectralC.rp] using hh
  apply le_trans _ hrow
  have hgr : (Window.g c i:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg
  exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hgr
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (sq_nonneg _)

private def eligible : Stage → ℚ → Prop
  | .s52,a => a<2^53 | .s53,a => a<2^54 | .s54,a => a<2^55 | .s55,a => a<2^56
  | .s56,a => a<2^57 | .s57,a => a<2^58 | .s58,a => a<2^60 | .s60,a => a<2^64 | .s64,_ => True

private theorem eligible_mono (s : Stage) {x y : ℚ} (h : x≤y) (hy : eligible s y) : eligible s x := by
  cases s <;> first | exact h.trans_lt hy | trivial

private theorem choose {p : ℕ} (h : 2^52≤p) : ∃ s, floor s ≤ p ∧ eligible s (p:ℚ) := by
  by_cases h64 : 2^64≤p
  · exact ⟨.s64,h64,trivial⟩
  by_cases h60 : 2^60≤p
  · exact ⟨.s60,h60,show (p:ℚ)<2^64 by exact_mod_cast lt_of_not_ge h64⟩
  by_cases h58 : 2^58≤p
  · exact ⟨.s58,h58,show (p:ℚ)<2^60 by exact_mod_cast lt_of_not_ge h60⟩
  by_cases h57 : 2^57≤p
  · exact ⟨.s57,h57,show (p:ℚ)<2^58 by exact_mod_cast lt_of_not_ge h58⟩
  by_cases h56 : 2^56≤p
  · exact ⟨.s56,h56,show (p:ℚ)<2^57 by exact_mod_cast lt_of_not_ge h57⟩
  by_cases h55 : 2^55≤p
  · exact ⟨.s55,h55,show (p:ℚ)<2^56 by exact_mod_cast lt_of_not_ge h56⟩
  by_cases h54 : 2^54≤p
  · exact ⟨.s54,h54,show (p:ℚ)<2^55 by exact_mod_cast lt_of_not_ge h55⟩
  by_cases h53 : 2^53≤p
  · exact ⟨.s53,h53,show (p:ℚ)<2^54 by exact_mod_cast lt_of_not_ge h54⟩
  · exact ⟨.s52,h,show (p:ℚ)<2^53 by exact_mod_cast lt_of_not_ge h53⟩

private theorem root_prices (s : Stage) :
    ∀ j : Fin 9, eligible s (highRow j).anchor →
    (2^55 ≤ floor s → (lower .chamber s:ℚ) ≤ (highRow j).g) ∧ (upper .chamber s:ℚ) ≤ (highRow j).B := by
  cases s <;> unfold eligible <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 40000 in
private theorem layer_prices (s : Stage) :
    ∀ k : Fin 310, 2^52≤(bandOf k).1 → eligible s ((bandOf k).1:ℚ) →
    (2^56 ≤ floor s → (lower .layer s:ℚ) ≤ (params k .layer).g) ∧ (upper .layer s:ℚ) ≤ (params k .layer).B := by
  cases s <;> unfold eligible <;> decide +kernel

theorem forms (c : Cut) (late : Stage) {p : ℕ} [Fact p.Prime] (paid : Paid c)
    (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle) (hp3 : p%4=3)
    (hp : floor late ≤ p) {g B : ℚ} (prices : (lower c late:ℚ)≤g ∧ (upper c late:ℚ)≤B)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : Space c p) :
    -((g:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ ∧
      ⟪v,cutOp (physical c) hne v⟫_ℝ ≤ (1+(B:ℝ)/p)*‖v‖^2 := by
  constructor
  · apply le_trans _ (grid_lower c late hp paid hp3 w m f hne v)
    have hg : (lower c late:ℝ) ≤ (g:ℝ) := by exact_mod_cast prices.1
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hg
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (sq_nonneg _)
  · apply (grid_upper c late hp paid hp3 w m f hne v).trans
    have hB : (upper c late:ℝ) ≤ (B:ℝ) := by exact_mod_cast prices.2
    exact mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right hB (Nat.cast_nonneg p)) 1) (sq_nonneg _)

private theorem below_next (s : Stage) {n : ℕ} (hn : n=55 ∨ n=56) {p : ℕ}
    (hp : 2^n≤p) (he : eligible s (p:ℚ)) : 2^n ≤ floor s := by
  have hq : (2:ℚ)^n ≤ p := by exact_mod_cast hp
  rcases hn with rfl|rfl <;> cases s <;> first | decide +kernel | (norm_num [eligible] at he hq; linarith)

private theorem band_split : ∀ k : Fin 310, 2^52 ≤ (bandOf k).1 ∨ (bandOf k).2 ≤ 2^52 := by decide +kernel

/-- The one-frequency Gram of the normalized physical LL22 cut at the
three short initial intervals where the signed full-space argument needs a sharper lower bound. -/
def PhysicalLayerGrams : Prop := ∀ (i : DegreeBounds.I) (p : ℕ) [Fact p.Prime], p%4=3 →
    Sarkozy.HistoricalHigh.Midpoint.floor i≤p → p<MidpointBounds.start .layer i →
    ∀ hne, DegreeGram.OneTest (physical .layer) (p:=p) hne (DegreeBounds.budget i:ℝ)

/-- The scalar conditional variance of the actual integer counts of opposite-half
completions on a prescribed coordinate, on each of the three initial intervals. -/
def PhysicalLayerVariances : Prop := ∀ (i : DegreeBounds.I) (p : ℕ) [Fact p.Prime], p%4=3 →
    Sarkozy.HistoricalHigh.Midpoint.floor i≤p → p<MidpointBounds.start .layer i →
    ∀ (j : Site .layer) (x : Site .layer→ZMod p), x∈injLabellings (ZMod p) Sarkozy.SpectralD.Root.LL22.halfGraph →
    Sarkozy.SpectralD.Root.LL22.Ncount x≠0 → DegreeBounds.relativeVariance j x≤(DegreeBounds.localPrice i:ℝ)

theorem physicalLayerVariances (w : Target.Weil) : PhysicalLayerVariances := by
  intro i p _ _ hlo _ j x hx hN
  have hp : floor (DegreeBounds.stage i)≤p := by rwa [DegreeBounds.floor_eq]
  have hp52 := (floor52 (DegreeBounds.stage i)).trans hp
  exact Exposure.verified i hp (weilBound_of_target w p (by omega)) j x hx hN

theorem layerGrams_of_variances (paid : Paid .layer) (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (hv : PhysicalLayerVariances) : PhysicalLayerGrams := by
  intro i p _ hp3 hlo hhi hn
  exact DegreeBounds.one_test_of_local hn i (by rwa [DegreeBounds.floor_eq]) paid hp3 w m f (hv i p hp3 hlo hhi)

theorem belowLayer_of_grams (paid : Paid .layer) (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (gram : PhysicalLayerGrams) : BelowLayer := by
  intro k p _ hp3 hlo hhi hgap hne v
  obtain ⟨i,hloi,hupi⟩ : ∃ i : DegreeBounds.I, Sarkozy.HistoricalHigh.Midpoint.floor i≤p ∧
      p<MidpointBounds.start .layer i := by
    rcases hgap with h|h|h
    · exact ⟨.s53,h⟩
    · exact ⟨.s54,h⟩
    · exact ⟨.s55,h⟩
  have h52 : 2^52≤p := (show 2^52≤Sarkozy.HistoricalHigh.Midpoint.floor i by cases i <;> decide +kernel).trans hloi
  have hb := (band_split k).resolve_right (by omega)
  have hend : MidpointBounds.start .layer i ≤ windowEnd (MidpointBounds.idx i) := by cases i <;> decide +kernel
  have hprice := window_layer_prices (MidpointBounds.idx i) k hb (hlo.trans_lt (hupi.trans_le hend))
  have high : (MidpointBounds.g .layer i:ℝ) ≤ ((params k .layer).g:ℝ) := by exact_mod_cast hprice
  have hh := DegreeBounds.lower i (by rwa [DegreeBounds.floor_eq]) paid hp3 w m f hne (gram i p hp3 hloi hupi hne) v
  exact (mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right high
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (sq_nonneg _)).trans hh

theorem high_band (paid : Paid .chamber) (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle) : RemainingHighRoot := by
  intro p _ hp3 hlo _
  dsimp only
  intro hne v
  let j := activeHigh p hlo
  have he : j ∈ highEligible p := Finset.max'_mem _ _
  have hj : (highRow j).anchor ≤ (p:ℚ) := (Finset.mem_filter.mp he).2
  obtain ⟨s,hs,he⟩ := choose hlo
  have hh := root_prices s j (eligible_mono s hj he)
  refine ⟨?_,(forms .chamber s paid w m f hp3 hs ⟨le_rfl,hh.2⟩ hne v).2⟩
  by_cases h55 : 2^55≤p
  · exact (forms .chamber s paid w m f hp3 hs ⟨hh.1 (below_next s (Or.inl rfl) h55 he),hh.2⟩ hne v).1
  · obtain ⟨i,hfloor,hend⟩ := choose_window hlo (by omega)
    exact window_lower .chamber i ((chamber_floor i).le.trans hfloor) paid hp3 w m f
      (window_root_prices i j (hj.trans_lt (by exact_mod_cast hend))) hne v

theorem layer_band (paid : Paid .layer) (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (rest : BelowLayer) : RemainingLayer := by
  intro k p _ hp3 hlo hhi _
  dsimp only
  by_cases h52 : 2^52 ≤ p
  · obtain ⟨s,hs,he⟩ := choose h52
    have hb := (band_split k).resolve_right (by omega)
    have hh := layer_prices s k hb (eligible_mono s (by exact_mod_cast hlo) he)
    intro hne v
    refine ⟨?_,(forms .layer s paid w m f hp3 hs ⟨le_rfl,hh.2⟩ hne v).2⟩
    by_cases h56 : 2^56≤p
    · exact (forms .layer s paid w m f hp3 hs ⟨hh.1 (below_next s (Or.inr rfl) h56 he),hh.2⟩ hne v).1
    · obtain ⟨i,hfloor,hend⟩ := choose_window h52 (by omega)
      by_cases hstart : earlyStart .layer i ≤ p
      · exact window_lower .layer i hstart paid hp3 w m f
          (window_layer_prices i k hb (hlo.trans_lt hend)) hne v
      · exact rest k p hp3 hlo hhi (layer_gap i hfloor (by omega)) hne v
  · have hindex : ∀ j : Fin 310, (bandOf j).1 < 2^52 → j.val<301 := by decide +kernel
    let b : Fin 301 := ⟨k.val,hindex k (by omega)⟩
    intro hne v
    exact LowLayer.forms b hlo paid hp3 w m f hne v

end Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.UpperCapsPaper Sarkozy.BlockAdapter Sarkozy.BlockInputs Sarkozy.PartV Sarkozy.FiveType.TwoCoord
open RootFrame.HistoricalGrid

theorem low_chamber_of_paid (paid : Paid .chamber) (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle) :
  ∀ (k : Fin 310), k.val < 301 → ∀ (p : ℕ) [Fact p.Prime],
    p%4=3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      ChamberCutCap .L (ZMod 2) (params k .root).g (params k .root).B p := by
  intro k hk p _ hp3 hlo _ hne v
  let b : Fin 301 := ⟨k.val,hk⟩
  exact ⟨RootFrame.LowChamber.lower b hlo paid hp3 w m f hne v,
    RootFrame.LowChamber.upper b hlo paid hp3 w m f hne v⟩

structure HistoricalResidualBandInputs : Prop where
  rows : ∀ k, JointRows.PrimeResidualRows k
  LL20 : Paid .chamber
  LL22 : Paid .layer

theorem HistoricalResidualBandInputs.toResidual (h : HistoricalResidualBandInputs)
    (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle) : ResidualBandPrimeInputs where
  rows k := (h.rows k).toPhysicalRows f
  lowRoot := low_chamber_of_paid h.LL20 w m f
  highRoot := high_band h.LL20 w m f
  layer := layer_band h.LL22 w m f (belowLayer_of_grams h.LL22 w m f (layerGrams_of_variances h.LL22 w m f (physicalLayerVariances w)))

end Sarkozy.RecordInduction.UpperPrime
