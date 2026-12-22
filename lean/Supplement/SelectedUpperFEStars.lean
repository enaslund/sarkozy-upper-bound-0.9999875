module

public import Supplement.SelectedUpperFEGeometry
public import Sarkozy.SecondOrder.StarBudgets
public import Sarkozy.PartV.PositiveRoot

/-! The FE22 star row is constant. The star quadratic form vanishes on a
centered translation-invariant vector. Both assertions concern the complete
physical star operator. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE

open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.InfluenceGlue Sarkozy.SecondOrder
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

noncomputable def starMean (p : ℕ) [Fact p.Prime] : ℝ :=
  -starBEven D.Nset (Spectral.starCoef (p := p) D) / p

theorem starMean_bound : |starMean p| ≤ 4608 / p := by
  have hc (T : Finset D.cut.Half) :
      |starCoeff D.Nset (Spectral.starCoef (p := p) D) T| ≤ 9 := by
    apply (starCoeff_abs_le D.Nset (Spectral.starCoef (p := p) D) (Spectral.starCoef_abs_le D) T).trans
    exact_mod_cast half_card.le
  unfold starMean starBEven
  rw [abs_div,abs_neg,show |(p:ℝ)| = p from abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ T : Finset D.cut.Half, |starCoeff D.Nset (Spectral.starCoef (p := p) D) T| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
       _ ≤ ∑ _T : Finset D.cut.Half, (9:ℝ) := sum_le_sum fun T _ => hc T
       _ = 4608 := by rw [sum_const,card_univ,Fintype.card_finset,half_card,nsmul_eq_mul]; norm_num

theorem star_function (hp2 : p ≠ 2) {x : D.cut.Half → ZMod p} (hx : Function.Injective x) :
    Spectral.starFunction D.Nset (Spectral.starCoef (p := p) D) x = starMean p := by
  let : LinearOrder D.cut.Half := LinearOrder.lift' (D.order.symm · |>.val)
    (fun _ _ h => D.order.symm.injective (Fin.ext h))
  rw [starFunction_eq hp2 _ _ hx]
  suffices h : ∀ i : D.cut.Half, pivotF supports3 (starCoeff D.Nset (Spectral.starCoef (p := p) D)) i x = 0 by
    simp only [h,sum_const_zero,zero_sub,starMean,neg_div]
  intro i
  apply sum_eq_zero
  intro T hT
  have h3 := supports3_card (mem_filter.mp hT).1
  suffices h : starCoeff D.Nset (Spectral.starCoef (p := p) D) T = 0 by rw [h,zero_mul]
  apply sum_eq_zero
  intro k _
  have h : ¬ T ⊆ D.Nset k := fun ht => (by omega : ¬ T.card ≤ 2) ((card_le_card ht).trans (cross_degree k))
  simp only [h, ↓reduceIte]

theorem star_constant (hp2 : p ≠ 2) (hne : (injLabellings (ZMod p) D.G).Nonempty) :
    Spectral.starOp D hne (Spectral.cutOne D hne) = (2 * starMean p) • Spectral.cutOne D hne := by
  have hfun : l2Map (D.halfLaw hne) (Spectral.starFunction D.Nset (Spectral.starCoef (p := p) D)) =
      (starMean p) • Spectral.cutOne D hne := by
    ext x
    simp only [l2Map_ofLp,Spectral.cutOne,PiLp.smul_apply,smul_eq_mul,mul_one]
    by_cases hx : (D.halfLaw hne).weight x = 0
    · simp [hx]
    · rw [star_function hp2 (Spectral.injective_of_halfLaw_ne_zero D hne hx),mul_comm]
  rw [Spectral.stars_c D hp2 hne,hfun,inner_smul_right,real_inner_self_eq_norm_sq,Spectral.norm_cutOne]
  norm_num
  rw [two_mul,add_smul]

def Invariant (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) : Prop :=
  ∀ (c : ZMod p) (x : D.cut.Half → ZMod p), v.ofLp (fun i => x i + c) = v.ofLp x

theorem weight_shift (hne : (injLabellings (ZMod p) D.G).Nonempty)
    (c : ZMod p) (x : D.cut.Half → ZMod p) :
    (D.halfLaw hne).weight (fun i => x i+c) = (D.halfLaw hne).weight x :=
  PartV.graphLaw_weight_translate D.halfGraph (D.half_nonempty hne) c x

theorem star_centered (hne : (injLabellings (ZMod p) D.G).Nonempty)
    (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) (hinv : Invariant v) (h0 : ⟪Spectral.cutOne D hne,v⟫_ℝ=0) :
    ⟪v,Spectral.starOp D hne v⟫_ℝ = 0 := by
  suffices h : ∀ k (g : ZMod p → ℝ), ⟪l2Map (D.halfLaw hne) (fun x => g (x k)),v⟫_ℝ=0 from
    Spectral.starOp_perp D hne v v h h
  intro k g
  rw [Spectral.inner_l2Map_left]
  let f := fun x : D.cut.Half → ZMod p => Real.sqrt ((D.halfLaw hne).weight x)*v.ofLp x
  have hf (c : ZMod p) (x : D.cut.Half → ZMod p) : f (fun i => x i+c) = f x := by
    simp only [f,weight_shift hne c x,hinv c x]
  have hmass : ∑ x, f x = 0 := by
    rw [Spectral.cutOne,Spectral.inner_l2Map_left] at h0
    simpa only [mul_one,f] using h0
  have hshift (c : ZMod p) : ∑ x, f x*g (x k+c) = ∑ x, f x*g (x k) := by
    have h := (Cx.shiftEquiv (U:=D.cut.Half) c).symm.sum_comp (fun x => f x*g (x k))
    simpa only [show ∀ x, (Cx.shiftEquiv (U:=D.cut.Half) c).symm x = fun i => x i+c from fun _ => rfl, hf] using h
  have hsum : ∑ c : ZMod p, ∑ x, f x*g (x k+c) = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    have htranslate (x : D.cut.Half → ZMod p) : ∑ c, g (x k+c) = ∑ c, g c :=
      Fintype.sum_equiv (Equiv.addLeft (x k)) _ _ fun _ => rfl
    simp_rw [htranslate]
    rw [← sum_mul,hmass,zero_mul]
  simp only [hshift,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hsum
  have hs := (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  convert hs using 1
  apply sum_congr rfl
  intro x _
  dsimp only [f]
  ring

end Sarkozy.RecordInduction.UpperPrime.FE
