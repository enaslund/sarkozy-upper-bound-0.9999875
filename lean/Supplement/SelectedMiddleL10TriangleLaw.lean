module

public import Supplement.SelectedMiddleL10Incidence
public import Sarkozy.BlockRows.Product

/-! Uniform cyclic triangles and maximal correlation of the two unrestricted
triangles before imposing disjointness of their six labels. -/

@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
open Finset Sarkozy.Cuts Sarkozy.Peyre Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev points (p : ℕ) [Fact p.Prime] := FiniteLaw.uniform (ZMod p)

/-- The ordered edge and its completing vertex in a uniformly sampled
cyclic triangle. -/
noncomputable def joint (h3 : p%4=3) : FiniteLaw (Arc p × ZMod p) where
  weight x := ((arcLaw p).product (points p)).weight x * K x.1 x.2
  nonneg x := mul_nonneg (((arcLaw p).product (points p)).nonneg x) (by unfold K; split_ifs <;> positivity)
  total := by
    change ((arcLaw p).product (points p)).expect (fun x => K x.1 x.2) = 1
    rw [FiniteLaw.expect_product]
    simp only [points,row_normalized h3,FiniteLaw.expect_const]

theorem expect_joint (h3 : p%4=3) (f : Arc p × ZMod p → ℝ) :
    (joint h3).expect f = (arcLaw p).expect (fun e => (points p).expect (fun a => K e a * f (e,a))) := by
  rw [← FiniteLaw.expect_product (arcLaw p) (points p) (fun x => K x.1 x.2*f x)]
  unfold FiniteLaw.expect
  exact sum_congr rfl fun x _ => mul_assoc _ _ _

theorem arc_marginal (h3 : p%4=3) (f : Arc p → ℝ) : (joint h3).expect (fun x => f x.1) = (arcLaw p).expect f := by
  rw [expect_joint]
  exact (arcLaw p).expect_congr fun e => by dsimp only; rw [FiniteLaw.expect_mul_const,row_normalized h3,one_mul]

theorem point_marginal (h3 : p%4=3) (f : ZMod p → ℝ) : (joint h3).expect (fun x => f x.2) = (points p).expect f := by
  rw [expect_joint,Cuts.expect_comm]
  exact (points p).expect_congr fun a => by dsimp only; rw [FiniteLaw.expect_mul_const,column_normalized h3,one_mul]

theorem triangle_corr (h3 : p%4=3) : maxCorr (joint h3) Prod.fst Prod.snd ≤ Real.sqrt (3/(p:ℝ)) := by
  apply maxCorr_le_of_corrLe (Real.sqrt_nonneg _)
  intro f g _ hg
  rw [point_marginal] at hg
  rw [arc_marginal h3 (fun e => f e^2),point_marginal h3 (fun a => g a^2),expect_joint]
  have he : (arcLaw p).expect (fun e => (points p).expect (fun a => K e a*(f e*g a))) =
      ip (arcLaw p) f (recOp (points p) K g) := by
    refine (arcLaw p).expect_congr fun e => ?_
    change _ = f e * (points p).expect _
    rw [← FiniteLaw.expect_const_mul]
    exact (points p).expect_congr fun a => by ring
  rw [he]
  exact (abs_ip_le (arcLaw p) f _).trans ((mul_le_mul_of_nonneg_left (centered_norm h3 g hg)
    (Real.sqrt_nonneg _)).trans_eq (by unfold nrm ip; simp only [← sq]; ring))

theorem triangle_corr_swap (h3 : p%4=3) : maxCorr (joint h3) Prod.snd Prod.fst ≤ Real.sqrt (3/(p:ℝ)) := by
  apply maxCorr_le_of_corrLe (Real.sqrt_nonneg _)
  intro f g hf hg
  have h := corrLe_of_maxCorr_le (triangle_corr h3) g f hg hf
  simpa only [mul_comm (f _),mul_right_comm] using h

abbrev Obs (p : ℕ) [Fact p.Prime] := Arc p × ZMod p
private abbrev tagged (b : Bool) (x : Obs p) : Sum (Arc p) (ZMod p) := if b then .inr x.2 else .inl x.1

private theorem expect_pi_two {Ω : Type*} [Fintype Ω] (ν : FiniteLaw Ω) (f : Ω → Ω → ℝ) :
    (FiniteLaw.pi (fun _ : Bool => ν)).expect (fun x => f (x false) (x true)) =
      ν.expect (fun x => ν.expect (fun y => f x y)) := by
  have eq := (Equiv.boolArrowEquivProd Ω).sum_comp
    (fun xy => (ν.weight xy.1 * ν.weight xy.2) * f xy.1 xy.2)
  simp only [FiniteLaw.expect,FiniteLaw.pi,Fintype.prod_bool,Equiv.boolArrowEquivProd_apply] at eq ⊢
  rw [Fintype.sum_prod_type] at eq
  simpa only [mul_sum,mul_assoc,mul_left_comm,mul_comm] using eq

private theorem paired_corr (h3 : p%4=3) :
    maxCorr ((joint h3).product (joint h3))
      (fun x => (x.1.1,x.2.2)) (fun x => (x.2.1,x.1.2)) ≤ Real.sqrt (3/(p:ℝ)) := by
  let ν := joint h3
  let F (b : Bool) (x : Obs p) := tagged b x
  let G (b : Bool) (x : Obs p) := tagged (!b) x
  have hh (b : Bool) : maxCorr ν (F b) (G b) ≤ Real.sqrt (3/(p:ℝ)) := by
    cases b
    · exact (maxCorr_mono ν (fun _ _ h => congrArg Sum.inl h)
        (fun _ _ h => congrArg Sum.inr h)).trans (triangle_corr h3)
    · exact (maxCorr_mono ν (fun _ _ h => congrArg Sum.inr h)
        (fun _ _ h => congrArg Sum.inl h)).trans (triangle_corr_swap h3)
  let μ := FiniteLaw.pi (fun _ : Bool => ν)
  have h := BlockRows.maxCorr_pi_le (fun _ : Bool => ν) F G (Real.sqrt_nonneg _) hh
  have h' : maxCorr μ (fun x => ((x false).1,(x true).2)) (fun x => ((x true).1,(x false).2)) ≤ Real.sqrt (3/(p:ℝ)) := by
    refine (maxCorr_mono μ ?_ ?_).trans h
    · exact fun _ _ hh => Prod.ext (Sum.inl.inj (congrFun hh false)) (Sum.inr.inj (congrFun hh true))
    · exact fun _ _ hh => Prod.ext (Sum.inl.inj (congrFun hh true)) (Sum.inr.inj (congrFun hh false))
  refine (le_of_eq (maxCorr_eq_of_pairLaw _ μ _ _ _ _ ?_)).trans h'
  intro φ
  rw [FiniteLaw.expect_product]
  exact (expect_pi_two ν (fun x y => φ (x.1,y.2) (y.1,x.2))).symm

/-- The half-laws of the unrestricted pair of directed triangles. -/
theorem paired_left (h3 : p%4=3) (f : Obs p → ℝ) :
    ((joint h3).product (joint h3)).expect (fun x => f (x.1.1,x.2.2)) =
      ((arcLaw p).product (points p)).expect f := by
  rw [FiniteLaw.expect_product,FiniteLaw.expect_product]
  dsimp only
  calc _ = _ := (joint h3).expect_congr fun x => point_marginal h3 (fun a => f (x.1,a))
       _ = _ := arc_marginal h3 (fun e => (points p).expect (fun a => f (e,a)))

theorem paired_right (h3 : p%4=3) (f : Obs p → ℝ) :
    ((joint h3).product (joint h3)).expect (fun x => f (x.2.1,x.1.2)) =
      ((arcLaw p).product (points p)).expect f := by
  rw [FiniteLaw.expect_product,FiniteLaw.expect_product,Cuts.expect_comm (arcLaw p) (points p)]
  dsimp only
  calc _ = _ := (joint h3).expect_congr fun x => arc_marginal h3 (fun e => f (e,x.2))
       _ = _ := point_marginal h3 (fun a => (arcLaw p).expect (fun e => f (e,a)))

/-- The flipped unrestricted triangle operator has lower Rayleigh bound
−√(3/p). The same physical test is used on both sides. -/
theorem paired_lower (h3 : p%4=3) (f : Obs p → ℝ) :
    -Real.sqrt (3/(p:ℝ)) * ((arcLaw p).product (points p)).expect (fun x => f x^2) ≤
      ((joint h3).product (joint h3)).expect (fun x => f (x.1.1,x.2.2)*f (x.2.1,x.1.2)) := by
  let μ := (arcLaw p).product (points p)
  let ν := (joint h3).product (joint h3)
  let L (x : Obs p × Obs p) : Obs p := (x.1.1,x.2.2)
  let R (x : Obs p × Obs p) : Obs p := (x.2.1,x.1.2)
  let c := center μ f
  have hm : μ.expect c = 0 := expect_center μ f
  have h := corrLe_of_maxCorr_le (paired_corr h3) c c ((paired_left h3 c).trans hm) ((paired_right h3 c).trans hm)
  rw [paired_left h3 (fun x => c x^2),paired_right h3 (fun x => c x^2),mul_assoc,Real.mul_self_sqrt (μ.second_moment_nonneg _)] at h
  have hq := μ.expect_sq_sub_mean f
  change μ.expect (fun x => c x^2) = _ at hq
  rw [hq] at h
  have hc : ν.expect (fun x => c (L x) * c (R x)) = ν.expect (fun x => f (L x)*f (R x))-(μ.expect f)^2 := by
    have ex (x) : c (L x)*c (R x) = f (L x)*f (R x) - (f (L x)*μ.expect f + μ.expect f*f (R x))+(μ.expect f)^2 := by dsimp [c,center]; ring
    simp_rw [ex]
    rw [FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_add,FiniteLaw.expect_mul_const,FiniteLaw.expect_const_mul,
      paired_left h3 f,paired_right h3 f,FiniteLaw.expect_const]
    change _ = _
    dsimp only [μ]
    ring
  have hn := neg_le_of_abs_le h
  change _ ≤ ν.expect (fun x => c (L x)*c (R x)) at hn
  rw [hc] at hn
  change _ ≤ ν.expect (fun x => f (L x)*f (R x))
  nlinarith only [hn,sq_nonneg (μ.expect f),mul_nonneg (Real.sqrt_nonneg (3/(p:ℝ))) (sq_nonneg (μ.expect f))]

end Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
