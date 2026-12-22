module

public import Supplement.SelectedUpperELObservedLower
public import Supplement.PhysicalUpperLineEdgeAngle
public import Sarkozy.Cuts.CutCount

/-! Norm comparison for the observed old line/edge cut. Its physical row
density is uniformly bounded below on every feasible half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL.Observed
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.TraceMixing Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime]

private theorem degree_bound (i : Fin D.cut.half.card) : D.tdeg i≤8 := by
  let v := (D.order i).1
  have h : ∀ u : Fin 3 × ZMod 6 × Fin 2,
      (univ.filter (fun y => twoLayerEdge typeE typeL u y || twoLayerEdge typeE typeL y u)).card ≤ 8 := by
    decide +kernel
  apply le_trans _ (h v)
  apply card_le_card
  intro y hy
  simp only [mem_filter,mem_univ,true_and] at hy
  have he := hy.1
  exact mem_filter.mpr ⟨mem_univ _, by
    rcases he with he | he
    · simp only [Bool.or_eq_true];exact Or.inl ((mem_edge _ _).mp he)
    · simp only [Bool.or_eq_true];exact Or.inr ((mem_edge _ _).mp he)⟩

omit [Fact p.Prime] in
private theorem error_small (hp : 2^47≤p) (i : Fin D.cut.half.card) :
    coarseErr (p:ℝ) (D.tdeg i) 36 ≤ 1/1000 := by
  have h := UpperRepair.Nine.Soft.Stars.Frame.radius hp
  have q : (p:ℝ)⁻¹≤(1/8000000:ℝ)^2 := by
    rw [←SpectralD.rp_sq]; exact pow_le_pow_left₀ h.1 h.2 2
  apply (coarseErr_mono (by positivity : 0<(p:ℝ)) (degree_bound i) (le_refl 36)).trans
  norm_num [coarseErr,div_eq_mul_inv]
  unfold SpectralC.rp at h
  linarith only [h.2,q]

omit [Fact p.Prime] in
private theorem cut_ratio (hp : 2^47≤p) :
    0<D.Rcut (fun t => coarseErr (p:ℝ) t 36) ∧ D.Rcut (fun t => coarseErr (p:ℝ) t 36)≤2 := by
  let e i := coarseErr (p:ℝ) (D.tdeg i) 36
  have h (i) : 0≤e i := coarseErr_nonneg (by positivity) _ _
  have u (i) : e i≤1/1000 := error_small hp i
  have pos i : 0<(1+e i)/(1-e i) := div_pos (by linarith [h i]) (by linarith [u i])
  have cap i : (1+e i)/(1-e i)≤1001/999 := (div_le_iff₀ (by linarith [u i])).mpr (by linarith [u i])
  constructor
  · exact prod_pos fun i _ => pos i
  · apply (prod_le_prod₀ (fun i _ => (pos i).le) (fun i _ => cap i)).trans
    have n : D.cut.half.card=18 := by simpa only [Fintype.card_coe] using half_card
    simp only [prod_const,card_univ,Fintype.card_fin,n]
    norm_num

theorem half_square (hp : 2^47≤p) (hW : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) D.G).Nonempty)
    (F : (D.cut.Half → ZMod p) → ℝ) :
    nrm (D.halfLaw hn) F^2 ≤ 2*(graphLaw D.G hn).expect (fun y => F (D.halfL y)^2) := by
  let μ := D.halfLaw hn
  let row := rowFun μ (fun x y => D.cutK x y/D.cutZ hn)
  have upper := cut_ratio hp
  have lower (x) (hx : μ.weight x≠0) : (1/2:ℝ)≤row x := by
    have b := D.rho_Rcut hW (nn:=36) (by decide +kernel) hn (fun i => by
      rw [ZMod.card]; linarith [error_small hp i]) ((PartV.graphLaw_weight_ne_zero _ _ _).mp hx)
    rw [ZMod.card] at b
    apply le_trans _ b.1
    rw [le_inv_comm₀ (by norm_num) upper.1]
    norm_num
    exact upper.2
  have E : (graphLaw D.G hn).expect (fun y => F (D.halfL y)^2) =
      μ.expect (fun x => F x^2*row x) := D.expect_halfL hn (fun x => F x^2)
  apply le_trans _ (mul_le_mul_of_nonneg_left E.symm.le (by norm_num))
  rw [UpperRepair.LineEdge.nrm_sq,←FiniteLaw.expect_const_mul]
  apply sum_le_sum
  intro x _
  by_cases hx : μ.weight x=0
  · change μ.weight x*_≤μ.weight x*_
    simp [hx]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  change F x*F x≤2*(F x^2*row x)
  nlinarith only [mul_le_mul_of_nonneg_left (lower x hx) (sq_nonneg (F x))]

end Sarkozy.RecordInduction.UpperPrime.EL.Observed
