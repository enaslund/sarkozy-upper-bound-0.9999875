module

public import Supplement.SelectedMiddleCoherentLayerTriangles
public import Sarkozy.PositiveRoots.CoherentDiagonalMaps

/-! On the full three-coordinate cube the raw star has squared map norm 1/p.
For a good pair of supports the off-diagonal double star restricted to
injective output triples has map norm at most 2/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.SpectralC Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD Sarkozy.L20Cap
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

theorem cube_uniform : cube p (Fin 3)=FiniteLaw.uniform (Triple p) := by
  rw [Sarkozy.Functional.uniform_pi_eq_pi_uniform]
  rfl

theorem triangle_star_gram (h3 : p%4=3) (S : Finset (Fin 3)) (hS : S.Nonempty) (f : Triple p→ℝ) :
    let μ := FiniteLaw.uniform (Triple p)
    kernelForm μ μ (fun x y => ip (fieldLaw p) (fun z=>StarMatrix.psi S z x) (fun z=>StarMatrix.psi S z y))
      f f ≤ (p:ℝ)⁻¹*nrm μ f^2 := by
  intro μ
  apply gram_le_of_map _ _ _ (by positivity)
  intro F
  rw [nrm_sq_expect]
  change μ.expect (fun x=>rawStarMap S F x^2)≤_
  simpa only [μ,cube_uniform] using cube_rawStar_sq h3 S hS F

noncomputable def gatedDouble (S T : Finset (Fin 3)) (x : Triple p) (z : ZMod p × ZMod p) : ℝ :=
  if Function.Injective x then offdiagFeature S T x z else 0

private theorem gated_map (S T : Finset (Fin 3)) (F : ZMod p × ZMod p → ℝ) (x : Triple p) :
    let π := (fieldLaw p).product (fieldLaw p)
    ip π (gatedDouble S T x) F =
      if Function.Injective x then starProduct S T (fun u v => if u=v then 0 else F (u,v)) x else 0 := by
  classical
  intro π
  unfold gatedDouble
  split
  · exact offdiagFeature_map S T F x
  · simp [Recentering.ip]

theorem triangle_double_gram (four : Target.FourCycle) (h2 : p≠2) (S T : Finset (Fin 3))
    (hS : S.Nonempty) (hT : T.Nonempty) (hcard : 2≤(S∪T).card) (f : Triple p → ℝ) :
    let μ := FiniteLaw.uniform (Triple p)
    let π := (fieldLaw p).product (fieldLaw p)
    kernelForm μ μ (fun x y => ip π (gatedDouble S T x) (gatedDouble S T y)) f f ≤
      (2*(p:ℝ)⁻¹)^2*nrm μ f^2 := by
  classical
  intro μ π
  apply gram_le_of_map _ _ _ (sq_nonneg _)
  intro F
  let R := fun u v => if u=v then (0:ℝ) else F (u,v)
  have norm : (fieldLaw p).expect (fun u => (fieldLaw p).expect (fun v => R u v ^2)) ≤ nrm π F^2 := by
    rw [nrm_sq_expect,FiniteLaw.expect_product]
    apply FiniteLaw.expect_mono; intro u
    apply FiniteLaw.expect_mono; intro v
    dsimp only [R]
    split <;> simp [sq_nonneg]
  have gated : μ.expect (fun x=> ip π (gatedDouble S T x) F ^ 2) ≤ 4*(p:ℝ)⁻¹^2*
      (fieldLaw p).expect (fun u => (fieldLaw p).expect (fun v => R u v^2)) := by
    have gp (x : Triple p) : Recentering.ip π (gatedDouble S T x) F =
        if Function.Injective x then starProduct S T R x else 0 := gated_map S T F x
    simp_rw [gp]
    change (FiniteLaw.uniform (Triple p)).expect (fun x => (if Function.Injective x then starProduct S T R x else 0)^2)≤_
    rw [←cube_uniform]
    by_cases eq : S=T
    · subst T
      rw [union_self] at hcard
      obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (by omega : 1<S.card)
      apply LE.le.trans _ (starProduct_equal_sq four h2 S hi hj ne R (fun _=>ite_eq_left rfl))
      apply FiniteLaw.expect_mono
      intro x
      by_cases hx : Function.Injective x
      · rw [ite_eq_left hx,ite_eq_right (hx.ne ne)]
      · rw [ite_eq_right hx,zero_pow (by decide : 2≠0)]
        exact sq_nonneg _
    · have rs := starProduct_distinct_sq h2 S T hS hT eq R
      have gate : (cube p (Fin 3)).expect (fun x=>(if Function.Injective x then starProduct S T R x else 0)^2) ≤
          (cube p (Fin 3)).expect (fun x=>starProduct S T R x^2) := by
        apply FiniteLaw.expect_mono; intro x; split <;> simp [sq_nonneg]
      have nn := (fieldLaw p).expect_nonneg (fun u => (fieldLaw p).expect_nonneg (fun v => sq_nonneg (R u v)))
      linarith only [gate,rs,mul_nonneg (sq_nonneg (p:ℝ)⁻¹) nn]
  exact gated.trans ((mul_le_mul_of_nonneg_left norm (by positivity)).trans_eq (by ring))

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
