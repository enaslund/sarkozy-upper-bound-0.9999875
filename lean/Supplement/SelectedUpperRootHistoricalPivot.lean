module

public import Supplement.SelectedUpperRootPivotNorm
import all Supplement.SelectedUpperRootPivotNorm
public import Sarkozy.UpperCapsPaper.StarPivotChecked

/-! The cross term in the signed pivot norm uses a freshly rounded square root
of each conditional second moment at the current anchor. This improves the
LL20 norm near the starts of the high intervals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Pivot

open Finset Sarkozy.SecondOrder Sarkozy.UpperCapsPaper.StarPivot Sarkozy.SpectralD.Root
  Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.SpectralD

open scoped InnerProductSpace

/-- Round the square root of the row's current second moment upward in units of 2^-10. -/
def currentD (q : ℚ) (w : Row) : ℚ :=
  (Nat.sqrt (2^20*secondCap q w).ceil.toNat+1 : ℕ) / (2^10:ℚ)

def currentSquare {V : Type*} [Fintype V] [LinearOrder V] (q : ℚ) (w : V → Row) : ℚ :=
  (∑ i,secondCap q (w i)) + 2*q*∑ i,(w i).K * ∑ j ∈ univ.filter (· < i),currentD q (w j)

/-- The direct-star analysis for the physical graph, with all per-vertex
rounding checked on its actual pivot order. -/
theorem centered_current {p : ℕ} [Fact p.Prime] (D : Cuts.SpecData Slot) [LinearOrder D.cut.Half]
    (hp : firstBand ≤ p) (q : ℚ) (hq : 1/Real.sqrt p ≤ (q:ℝ))
    (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (w : D.cut.Half → Row)
    (hn : Fintype.card D.cut.Half = 36)
    (hdeg : ∀ v,(graphNbrs D.halfGraph v).card=(w v).degree)
    (hw : ∀ v,good (w v) ∧ ((w v).degree=8 ∨ (w v).degree=10))
    (hD : ∀ v, secondCap q (w v) ≤ (currentD q (w v))^2)
    (hgrp : ∀ v,(w v).group.agreesWith
      (fun T : pivotGroup supports3 v => starCoeff D.Nset (starCoef (p:=p) D) T.val)
      (fun T => T.val.card-1)) :
    let H := l2Map (D.halfLaw hne) (starFunction D.Nset (starCoef (p:=p) D))
    let e := cutOne D hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ (1/Real.sqrt p)*Real.sqrt (currentSquare q w:ℝ) := by
  let r := 1/Real.sqrt p
  have hr : 0≤r := by dsimp [r]; positivity
  have ht : r ≤ (rHi:ℝ) := (one_div_le_one_div_of_le
    (Real.sqrt_pos.2 (by norm_num [firstBand] : (0:ℝ)< firstBand))
    (Real.sqrt_le_sqrt (by exact_mod_cast hp))).trans firstBand_r_le
  have h2 : p≠2 := by unfold firstBand at hp; omega
  have he' (v : D.cut.Half) := graphCountError_row (p:=p) D.halfGraph v _ hn (hdeg v) (hw v).2 hp
  have he (v : D.cut.Half) : graphCountError (p:=p) D.halfGraph v < 1 := by
    have h1 := he' v
    have h2 := den_floor (w v) (hw v).2 ht
    unfold Row.den at h2
    dsimp only [r] at h2
    linarith
  let L := graphPinned (weilBound_of_target W p h2) D.halfGraph (D.half_nonempty hne) he
  let b := starCoeff D.Nset (starCoef (p:=p) D)
  let m (i : D.cut.Half) := pivotD2 L supports3 b i
  let k (i : D.cut.Half) := pivotK L supports3 b i
  have hmk (v : D.cut.Half) : m v ≤ (secondCap q (w v):ℝ) ∧
      m v ≤ (currentD q (w v):ℝ)^2 ∧ k v ≤ ((w v).K:ℝ) := by
    have hs (T : pivotGroup supports3 v) : 1≤T.val.card-1 := by
      have h := supports3_card (mem_pivotGroup.mp T.2).1
      omega
    have hh := moments (w v) (hw v).2 (hw v).1 _ _ hs (hgrp v) hr hq ht (he' v)
    change pivD2 r (graphNbrs D.halfGraph v).card _ _ _ ≤ _ ∧
      pivD2 r (graphNbrs D.halfGraph v).card _ _ _ ≤ _ ∧
      pivK r (graphNbrs D.halfGraph v).card (Fintype.card D.cut.Half) _ _ _ ≤ _
    rw [hdeg v,hn]
    exact ⟨hh.1,hh.1.trans (by exact_mod_cast hD v),hh.2.2⟩
  have hD0 (i : D.cut.Half) : 0 ≤ (currentD q (w i):ℝ) := by unfold currentD; positivity
  have hK0 (i : D.cut.Half) : 0 ≤ ((w i).K:ℝ) := by unfold Row.K; positivity
  have hprev (i : D.cut.Half) : ∑ j ∈ univ.filter (· < i),Real.sqrt (m j) ≤
        ∑ j ∈ univ.filter (· < i),(currentD q (w j):ℝ) := sum_le_sum fun j _ =>
    Real.sqrt_le_iff.mpr ⟨hD0 j,(hmk j).2.1⟩
  have hbase : (∑ i,m i)+2*r*∑ i,k i*∑ j ∈ univ.filter (· < i),Real.sqrt (m j)
      ≤ (currentSquare q w:ℝ) := by
    unfold currentSquare
    push_cast
    apply add_le_add (sum_le_sum (fun i _ => (hmk i).1))
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ =>
      mul_le_mul (hmk i).2.2 (hprev i) (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (hK0 i)))
      (by positivity : 0 ≤ 2*r)).trans ?_
    exact mul_le_mul_of_nonneg_right (by gcongr) (sum_nonneg fun i _ =>
      mul_nonneg (hK0 i) (sum_nonneg fun j _ => hD0 j))
  apply (direct_star_inputs W M h2 D.halfGraph (D.half_nonempty hne) he D.Nset (starCoef (p:=p) D)).2.1.trans
  change Real.sqrt (r^2 * _) ≤ r * Real.sqrt _
  rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbase) hr

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Pivot
