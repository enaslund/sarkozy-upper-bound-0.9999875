module

public import Supplement.FourCycleProjectionMultiplicity
public import Supplement.PrincipalSeriesRows

/-! The two coordinate evaluations and the sum of a line function account for
all equivariant maps into the ordered-pair module from the line permutation
representation. Their images lie in the complex span of the elementary modes. -/

@[expose] public section

namespace Sarkozy.DLK
open Finset Sarkozy.Target Representation
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]
local notation "P" => Option (ZMod p)
local notation "Γ" => ProjectiveGroup p
local notation "X" => distinctPairs p
local notation "H" => Submodule.span ℂ (Set.ofPred (Elementary p))
local notation "R" => Principal.onLines (p := p) 1

private theorem const_mem (z : ℂ) : (fun _ : X => z) ∈ H := by
  convert (H).smul_mem z (Submodule.subset_span (Elementary.one : Elementary p 1)) using 1
  funext x
  change z = z*1
  rw [mul_one]

private def coordinate (b : Bool) (x : X) : P := if b then x.val.1 else x.val.2

private theorem centered_mem (b : Bool) (f : P → ℝ) (hf : ∑ x, f x = 0) :
    (fun x : X => (f (coordinate b x) : ℂ)) ∈ H := by
  have h₁ : (fun x : X => ((firstLift f + secondLift f) x : ℂ)) ∈ H :=
    Submodule.subset_span (Elementary.add f hf)
  have h₂ : (fun x : X => ((firstLift f - secondLift f) x : ℂ)) ∈ H :=
    Submodule.subset_span (Elementary.sub f hf)
  cases b
  · convert (H).smul_mem (1/2:ℂ) ((H).sub_mem h₁ h₂) using 1
    funext x
    simp [coordinate, firstLift, secondLift]
    ring
  · convert (H).smul_mem (1/2:ℂ) ((H).add_mem h₁ h₂) using 1
    funext x
    simp [coordinate, firstLift, secondLift]
    ring

private theorem real_coordinate_mem (b : Bool) (f : P → ℝ) :
    (fun x : X => (f (coordinate b x) : ℂ)) ∈ H := by
  let m := (∑ x, f x) / Fintype.card P
  let v (x : P) := f x - m
  have h0 : ∑ x, v x = 0 := by
    have hn : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [v, m, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  convert (H).add_mem (centered_mem b v h0) (const_mem (p := p) (m:ℂ)) using 1
  funext x
  simp [v]

private theorem complex_coordinate_mem (b : Bool) (f : P → ℂ) :
    (fun x : X => f (coordinate b x)) ∈ H := by
  convert (H).add_mem (real_coordinate_mem b (fun x => (f x).re))
    ((H).smul_mem Complex.I (real_coordinate_mem (p := p) b (fun x => (f x).im))) using 1
  funext x
  simpa [mul_comm] using (Complex.re_add_im (f (coordinate b x))).symm

private theorem lines_apply (g : Γ) (f : P → ℂ) (x : P) : R g f x = f ((g⁻¹).val x) := by
  change ((1 : (ZMod p)ˣ →* ℂˣ) _ : ℂ) * _ = _
  simp

private noncomputable def evalHom (w : Fin 3 → ℂ) : IntertwiningMap R (pairRep p) where
  toLinearMap := {
    toFun := fun f x => w 0 * f x.val.1 + w 1 * f x.val.2 + w 2 * ∑ t, f t
    map_add' := by intro f h; funext x; simp [sum_add_distrib]; ring
    map_smul' := by intro z f; funext x; simp [← mul_sum]; ring }
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    funext x
    change w 0 * (R g f x.val.1) + w 1 * (R g f x.val.2) + w 2 * ∑ t, R g f t =
      pairRep p g (fun x => w 0 * f x.val.1 + w 1 * f x.val.2 + w 2 * ∑ t, f t) x
    simp_rw [lines_apply, pairRep_apply]
    rw [Equiv.sum_comp (g⁻¹).val f]
    rfl

private noncomputable def evalLinear : (Fin 3 → ℂ) →ₗ[ℂ] IntertwiningMap R (pairRep p) where
  toFun := evalHom
  map_add' := by
    intro v w
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    funext x
    change (v 0+w 0)*f x.val.1 + (v 1+w 1)*f x.val.2 + (v 2+w 2)*(∑ t, f t) =
      (v 0*f x.val.1+v 1*f x.val.2+v 2*(∑ t, f t)) + (w 0*f x.val.1+w 1*f x.val.2+w 2*(∑ t, f t))
    ring
  map_smul' := by
    intro z w
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    funext x
    change (z*w 0)*f x.val.1 + (z*w 1)*f x.val.2 + (z*w 2)*(∑ t, f t) =
      z * (w 0*f x.val.1+w 1*f x.val.2+w 2*(∑ t, f t))
    ring

private theorem evalLinear_injective : Function.Injective (evalLinear (p := p)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have e (u : P) := congrArg (fun (l : IntertwiningMap R (pairRep p)) =>
    l (Pi.single u 1) (basePair p)) hw
  have e' (u : P) :
      w 0 * (Pi.single (M := fun _ : P => ℂ) u (1:ℂ) (some 0)) + w 1 * (Pi.single (M := fun _ : P => ℂ) u (1:ℂ) none) + w 2 = 0 := by
    have h := e u
    change w 0 * Pi.single (M := fun _ : P => ℂ) u 1 (some 0) + w 1 * Pi.single (M := fun _ : P => ℂ) u 1 none +
      w 2 * (∑ t : P, Pi.single (M := fun _ : P => ℂ) u 1 t) = 0 at h
    have hsum : ∑ t : P, Pi.single (M := fun _ : P => ℂ) u 1 t = 1 := by
      rw [sum_eq_single u]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rwa [hsum, mul_one] at h
  have hw2 : w 2 = 0 := by simpa [Pi.single_apply] using e' (some 1)
  have hw0 : w 0 = 0 := by simpa [Pi.single_apply,hw2] using e' (some 0)
  have hw1 : w 1 = 0 := by simpa [Pi.single_apply,hw2] using e' none
  funext i
  fin_cases i <;> assumption

private theorem line_pair_finrank : Module.finrank ℂ (IntertwiningMap R (pairRep p)) = 3 := by
  have h := pair_multiplicity_split R
  have hrow (a : (ZMod p)ˣ) (ha : a ≠ 1) : (R).character (splitDilation p a)⁻¹ = 2 := by
    rw [Principal.character_onLines]
    change (∑ x ∈ fixedLines (projectiveDilation a), _) = _
    simp [fixedLines_dilation ha]
  have hp1 : 1 ≤ p-1 := by have := hp.out.two_le; omega
  have hp0 : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.one_lt.ne')
  rw [sum_congr rfl (fun a ha => hrow a (ne_of_mem_erase ha)), sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card_units] at h
  simp [Fintype.card_option, ZMod.card, Nat.cast_sub hp1, Nat.cast_sub hp.out.one_le] at h
  have he : ((Module.finrank ℂ (IntertwiningMap R (pairRep p)) : ℕ) : ℂ) = 3 := by
    calc _ = _ := h
         _ = 3 := by field_simp; ring
  exact_mod_cast he

/-- Every line-to-pair intertwiner is a linear combination of evaluating the
input at the first point, evaluating it at the second, and summing over all points. -/
theorem line_intertwiner_mem_elementary (f : IntertwiningMap R (pairRep p)) (x : P → ℂ) : f x ∈ H := by
  have hd : Module.finrank ℂ (Fin 3 → ℂ) = Module.finrank ℂ (IntertwiningMap R (pairRep p)) := by
    rw [Module.finrank_fin_fun, line_pair_finrank]
  obtain ⟨w,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp evalLinear_injective f
  exact (H).add_mem ((H).add_mem ((H).smul_mem (w 0) (complex_coordinate_mem true x))
    ((H).smul_mem (w 1) (complex_coordinate_mem false x))) (const_mem (w 2 * ∑ t, x t))

/-- Every invariant pair function is constant by transitivity on ordered distinct pairs. -/
theorem trivial_intertwiner_mem_elementary (f : IntertwiningMap (Representation.trivial ℂ Γ ℂ) (pairRep p))
    (z : ℂ) : f z ∈ H := by
  have hf (x : X) : f z x = f z (basePair p) := by
    obtain ⟨g,hg⟩ := projectivePairAction_transitive x
    have hi := congrFun (IntertwiningMap.isIntertwining _ _ f g z) x
    change f z x = pairRep p g (f z) x at hi
    rw [pairRep_apply, ← hg, inv_smul_smul, hg] at hi
    exact hi
  rw [show f z = (fun _ => f z (basePair p)) from funext hf]
  exact const_mem _

end Sarkozy.DLK
