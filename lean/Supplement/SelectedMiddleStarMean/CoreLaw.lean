module

public import Supplement.SelectedMiddleStarMean.Graphs
public import Sarkozy.PositiveRoots.CoherentMassMoment

/-! The doubly edged distinctness graph sets the density to zero on every
collision. On four distinct admissible roots the density is exactly sixteen. -/
@[expose] public section
namespace Sarkozy.Variance.WeightedIdentityCertificate.FirstMoment
open Finset Sarkozy.L20Cap Sarkozy.Variance.CharacterGraph Sarkozy.Variance.WeightedMoment
open Sarkozy.JointRows.StarOps (expect_finset_sum)
open Sarkozy.PositiveRoots.CoherentFrame

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

noncomputable def weightedFirst : ℝ := (labelLaw (Fin 6) F).expect (fun x =>
  edgeProd F distinctGraph x * admPolynomial F x *
    softIntegrand F (x 0) (x 3) (x 1) (x 4) (x 2))

theorem weightedFirst_sum : weightedFirst F = ∑ a : Fin 5, ∑ h : Fin 16, firstValue F a h := by
  have e (x : Fin 6 → F) :
      edgeProd F distinctGraph x * admPolynomial F x *
          softIntegrand F (x 0) (x 3) (x 1) (x 4) (x 2) =
        ∑ a : Fin 5, ∑ h : Fin 16, starSign a * edgeProd F (firstGraph a h) x := by
    rw [softIntegrand_stars, admPolynomial_expand, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro h _
    rw [firstGraph, edgeProd_append, edgeProd_append]
    ring
  unfold weightedFirst
  simp_rw [e]
  simp only [expect_finset_sum, FiniteLaw.expect_const_mul, firstValue, moment]

variable {p : ℕ} [Fact p.Prime]

theorem weight_core (x : Fin 6 → ZMod p) :
    edgeProd (ZMod p) distinctGraph x * admPolynomial (ZMod p) x =
      if IsAdm p (x 0) (x 3) (x 1) (x 4) then 16 else 0 := by
  have different (a b : ZMod p) : chi (b-a)^2 = if a=b then 0 else 1 := by
    by_cases h : a=b
    · simp [h, chi_zero]
    · rw [ite_eq_right h, chi_sq_of_ne (sub_ne_zero.mpr (Ne.symm h))]
  have forward (a b : ZMod p) : chi (b-a)^2*(1+chi (b-a)) =
      if quadraticChar (ZMod p) (b-a)=1 then 2 else 0 := by
    by_cases h : b-a=0
    · simp [h, chi_zero]
    · rcases chi_of_ne h with e | e
      · rw [ite_eq_left ((chi_eq_one_iff _).mp e), e]; norm_num
      · have hne : quadraticChar (ZMod p) (b-a) ≠ 1 := by
          intro h1
          linarith [(chi_eq_one_iff _).mpr h1]
        rw [ite_eq_right hne, e]; norm_num
  calc
    _ = (chi (x 3-x 0)^2 * chi (x 4-x 1)^2) *
        (chi (x 1-x 0)^2*(1+chi (x 1-x 0))) * (chi (x 4-x 0)^2*(1+chi (x 4-x 0))) *
        (chi (x 1-x 3)^2*(1+chi (x 1-x 3))) * (chi (x 4-x 3)^2*(1+chi (x 4-x 3))) := by
      simp only [distinctGraph, edgeProd, admPolynomial]
      ring
    _ = _ := by
      rw [forward,forward,forward,forward,different,different]
      unfold IsAdm
      split_ifs <;> simp_all
      norm_num

theorem weightedFirst_rootOrder : weightedFirst (ZMod p) =
    (labelLaw (Fin 6) (ZMod p)).expect (fun x =>
      (if IsAdm p (x 0) (x 1) (x 2) (x 3) then 16 else 0) *
        softIntegrand (ZMod p) (x 0) (x 1) (x 2) (x 3) (x 4)) := by
  unfold weightedFirst
  rw [← label_expect_permute rootOrder]
  apply FiniteLaw.expect_congr
  intro x
  rw [weight_core]
  norm_num [rootOrder]
  split_ifs <;> simp_all

variable [Nonempty (CoreT (ZMod p))]

theorem weightedFirst_core (h3 : p % 4 = 3) :
    weightedFirst (ZMod p) = RootMarginal.Z4 (1/(p:ℝ)) *
      coreLaw.expect (fun C : CoreT (ZMod p) =>
        (RootMarginal.softW (C.val 0) (C.val 1) (C.val 2) (C.val 3) : ℝ)/p) := by
  rw [weightedFirst_rootOrder, label_expect_six,
    core_expect_admissible (fun a b c d => (RootMarginal.softW a b c d : ℝ)/p)]
  change (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, ∑ t : ZMod p, ∑ _z : ZMod p,
      (if IsAdm p a b c d then (16 : ℝ) else 0) * softIntegrand (ZMod p) a b c d t) / (p : ℝ)^6 = _
  have inner (a b c d : ZMod p) : (∑ t : ZMod p, ∑ _z : ZMod p,
      (if IsAdm p a b c d then (16 : ℝ) else 0) * softIntegrand (ZMod p) a b c d t) =
      (16 * p^2 : ℝ) * (if IsAdm p a b c d then (RootMarginal.softW a b c d : ℝ)/p else 0) := by
    by_cases h : IsAdm p a b c d
    · simp only [h, ite_true, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum, softIntegrand_sum]
      field_simp
    · simp [h]
  simp_rw [inner]
  simp only [← mul_sum]
  have hN : (16 : ℝ) * nAdm p = (p:ℝ)*(p-1)*(p-3)*(p-7) := by exact_mod_cast weightedMoment_nAdm p h3
  have hNpos : (nAdm p : ℝ) ≠ 0 := by
    have e : (Fintype.card (CoreT (ZMod p)) : ℝ) = (nAdm p : ℝ) := by exact_mod_cast (card_coreT_eq_nAdm (p:=p))
    rw [← e]
    positivity
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hZ : RootMarginal.Z4 (1/(p:ℝ)) = 16 * (nAdm p : ℝ) / (p:ℝ)^4 := by
    rw [hN]
    unfold RootMarginal.Z4
    field_simp
  rw [hZ]
  field_simp

end Sarkozy.Variance.WeightedIdentityCertificate.FirstMoment
