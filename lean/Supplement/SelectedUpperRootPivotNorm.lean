module

public import Supplement.SelectedUpperRootHighResidual
public import Sarkozy.UpperCapsPaper.StarPivotChecked

/-! High-prime evaluation of the signed ordered-star norm. The degree and six
moments in each row come from the Certificate 27.9 reconstruction. The
second moment is evaluated at the high-prime radius; the older D and K
witnesses suffice in the cross term. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Pivot

open Finset Sarkozy.SecondOrder Sarkozy.UpperCapsPaper.StarPivot Sarkozy.SpectralD.Root
  Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.SpectralD

open scoped InnerProductSpace

def secondCap (q : ℚ) (w : Row) : ℚ :=
  (w.group.a+q*(w.B+q*w.C))/(999/1000)

def squareCap {V : Type*} [Fintype V] [LinearOrder V] (q : ℚ) (w : V → Row) : ℚ :=
  (∑ i,secondCap q (w i)) + 2*q*∑ i,(w i).K * ∑ j ∈ univ.filter (· < i),(w j).D

private theorem den_floor (w : Row) (hd : w.degree=8 ∨ w.degree=10) {r : ℝ} (ht : r ≤ (rHi:ℝ)) :
    (999/1000:ℝ) ≤ w.den r := by
  have h : (999/1000:ℝ) ≤ w.den (rHi:ℝ) := by
    rcases hd with h|h <;> norm_num [Row.den,Row.α,Row.β,h,rHi,firstBand]
  apply h.trans
  unfold Row.den
  gcongr

private theorem moments {ι : Type*} [Fintype ι] (w : Row) (hd : w.degree=8 ∨ w.degree=10)
    (hw : good w) (b : ι → ℝ) (s : ι → ℕ) (hs : ∀ t,1 ≤ s t) (h : w.group.agreesWith b s)
    {q : ℚ} {r e : ℝ} (hr : 0≤r) (hq : r ≤ (q:ℝ)) (ht : r ≤ (rHi:ℝ))
    (he : e ≤ w.α*r + (w.β:ℝ)/firstBand) :
    pivD2 r w.degree e b s ≤ (secondCap q w:ℝ) ∧
    pivD2 r w.degree e b s ≤ (w.D:ℝ)^2 ∧ pivK r w.degree 36 e b s ≤ (w.K:ℝ) := by
  have hf := den_floor w hd ht
  have hden : 0 < w.den r := lt_of_lt_of_le (by norm_num) hf
  have hle : w.den r ≤ 1-e := sub_le_sub_left he _
  have hm := row_moments w r b s h (by rcases hd with h|h <;> simp [h])
  have hS : pivD2 r w.degree e b s ≤ w.second r := by
    apply le_trans _ hm.1.le
    exact div_le_div_of_nonneg_left (add_nonneg (pivA_nonneg b)
      (mul_nonneg hr (pivE_nonneg hr _ _ hs))) hden hle
  have hK : pivK r w.degree 36 e b s ≤ w.first r := by
    apply le_trans _ hm.2.le
    unfold pivK
    apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hden hle)
    have hU := pivU_nonneg b s
    have hV := pivV_nonneg b hs
    have hW := pivW_nonneg b s
    have hX := pivX_nonneg b s
    have hh : 0 ≤ (w.degree:ℝ) := Nat.cast_nonneg _
    have hdc : 0 ≤ (w.degree:ℝ)/2+(36:ℕ)-1 := by
      norm_num
      linarith
    positivity
  obtain ⟨_,hD,_,hK'⟩ := good_sound w hw hr ht
  refine ⟨hS.trans ?_,hS.trans hD,hK.trans hK'⟩
  unfold Row.second secondCap
  push_cast
  have hq0 := hr.trans hq
  apply div_le_div₀ (by positivity) _ (by norm_num) hf
  gcongr

/-- The direct-star analysis for the physical graph, with all per-vertex
rounding checked on its actual pivot order. -/
theorem centered {p : ℕ} [Fact p.Prime] (D : Cuts.SpecData Slot) [LinearOrder D.cut.Half]
    (hp : firstBand ≤ p) (q : ℚ) (hq : 1/Real.sqrt p ≤ (q:ℝ))
    (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (w : D.cut.Half → Row)
    (hn : Fintype.card D.cut.Half = 36)
    (hdeg : ∀ v,(graphNbrs D.halfGraph v).card=(w v).degree)
    (hw : ∀ v,good (w v) ∧ ((w v).degree=8 ∨ (w v).degree=10))
    (hgrp : ∀ v,(w v).group.agreesWith
      (fun T : pivotGroup supports3 v => starCoeff D.Nset (starCoef (p:=p) D) T.val)
      (fun T => T.val.card-1)) :
    let H := l2Map (D.halfLaw hne) (starFunction D.Nset (starCoef (p:=p) D))
    let e := cutOne D hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ (1/Real.sqrt p)*Real.sqrt (squareCap q w:ℝ) := by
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
      m v ≤ ((w v).D:ℝ)^2 ∧ k v ≤ ((w v).K:ℝ) := by
    have hs (T : pivotGroup supports3 v) : 1≤T.val.card-1 := by
      have h := supports3_card (mem_pivotGroup.mp T.2).1
      omega
    have hh := moments (w v) (hw v).2 (hw v).1 _ _ hs (hgrp v) hr hq ht (he' v)
    change pivD2 r (graphNbrs D.halfGraph v).card _ _ _ ≤ _ ∧
      pivD2 r (graphNbrs D.halfGraph v).card _ _ _ ≤ _ ∧
      pivK r (graphNbrs D.halfGraph v).card (Fintype.card D.cut.Half) _ _ _ ≤ _
    rwa [hdeg v,hn]
  have hD0 (i : D.cut.Half) : 0 ≤ ((w i).D:ℝ) := by unfold Row.D; positivity
  have hK0 (i : D.cut.Half) : 0 ≤ ((w i).K:ℝ) := by unfold Row.K; positivity
  have hprev (i : D.cut.Half) : ∑ j ∈ univ.filter (· < i),Real.sqrt (m j) ≤
        ∑ j ∈ univ.filter (· < i),((w j).D:ℝ) := sum_le_sum fun j _ =>
    Real.sqrt_le_iff.mpr ⟨hD0 j,(hmk j).2.1⟩
  have hbase : (∑ i,m i)+2*r*∑ i,k i*∑ j ∈ univ.filter (· < i),Real.sqrt (m j)
      ≤ (squareCap q w:ℝ) := by
    unfold squareCap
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
