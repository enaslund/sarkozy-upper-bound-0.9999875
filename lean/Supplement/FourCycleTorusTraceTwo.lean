module

public import Supplement.FourCycleNonsplit
import Mathlib.Tactic

/-! The nonsplit identity-class corrections in `eq:dl:trace2` of §15. -/

@[expose] public section

namespace Sarkozy.DLK

open Sarkozy.Characters Finset
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
local notation "U" => NormOneTorus (ZMod p) K

private theorem half_exponents (hp2 : p ≠ 2) :
    2 * (p / 2) + 1 = p ∧ 2 * ((p + 1) / 2) = p + 1 ∧ p / 2 + 1 = (p + 1) / 2 := by
  obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two hp.out hp2
  omega

private theorem torus_pow_order (s : U) : (s.val : K) ^ (p + 1) = 1 := by
  have h := congrArg Units.val ((mem_rootsOfUnity _ _).mp s.property)
  simpa only [ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] using h

private theorem half_pow_cases (hp2 : p ≠ 2) (s : U) :
    (s.val : K) ^ ((p + 1) / 2) = 1 ∨ (s.val : K) ^ ((p + 1) / 2) = -1 := by
  apply sq_eq_one_iff.mp
  rw [← pow_mul, Nat.mul_comm, (half_exponents hp2).2.1, torus_pow_order]

/-- The order-two character of the nonsplit torus: its value is the sign of the
half power of the torus element in the extension field. -/
noncomputable def normOneParity [CharP K p] (hp2 : p ≠ 2) : U →* ℂˣ where
  toFun s := if (s.val : K) ^ ((p + 1) / 2) = 1 then 1 else -1
  map_one' := by simp
  map_mul' s t := by
    let : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le hp2.symm⟩
    have hn : (-1 : K) ≠ 1 := CharP.neg_one_ne_one K p
    rcases half_pow_cases hp2 s with hs | hs <;>
      rcases half_pow_cases hp2 t with ht | ht <;> simp [mul_pow, hs, ht, hn]

variable [CharP K p] [Fintype K] [Algebra (ZMod p) K]

private theorem trace_sub_two_pow (hp2 : p ≠ 2) (h₂ : Module.finrank (ZMod p) K = 2)
    {s : U} (hs : s ≠ 1) :
    ((quadraticChar (ZMod p) (Algebra.trace (ZMod p) K (s.val : K) - 2) : ℤ) : K) =
      -((s.val : K) ^ ((p + 1) / 2)) := by
  let x : K := s.val
  let a := Algebra.trace (ZMod p) K x - 2
  have hx : x ≠ 0 := s.val.ne_zero
  have hx1 : x ≠ 1 := fun h => hs (Subtype.ext (Units.ext h))
  have hdiff : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have ha : algebraMap (ZMod p) K a = (x - 1)^2 / x := by
    change algebraMap (ZMod p) K (Algebra.trace (ZMod p) K (s.val : K) - 2) = _
    rw [map_sub, map_ofNat, normOne_algebraMap_trace h₂]
    change x + x⁻¹ - 2 = _
    field_simp
    ring
  have hpows := half_exponents hp2
  have hxp : x ^ p = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact torus_pow_order s
  have hsub : (x - 1) ^ (2 * (p / 2)) = -x⁻¹ := by
    apply mul_right_cancel₀ hdiff
    rw [← pow_succ, hpows.1, sub_pow_char, hxp, one_pow]
    field_simp
    ring
  have he := congrArg (algebraMap (ZMod p) K)
    (quadraticChar_eq_pow_of_char_ne_two' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n]) a)
  rw [map_intCast, map_pow, ZMod.card, ha, div_pow, ← pow_mul, hsub] at he
  have hhalf : x ^ ((p + 1) / 2) = 1 ∨ x ^ ((p + 1) / 2) = -1 := half_pow_cases hp2 s
  change ((quadraticChar (ZMod p) a : ℤ) : K) = _
  calc
    _ = -x⁻¹ / x ^ (p / 2) := he
    _ = -(x ^ ((p + 1) / 2))⁻¹ := by
      rw [← hpows.2.2, pow_succ, mul_inv_rev, div_eq_mul_inv, neg_mul]
    _ = -(x ^ ((p + 1) / 2)) := by rcases hhalf with h | h <;> simp [h]

/-- For a nonidentity element of the nonsplit torus, the sign of the trace
difference from 2 is the negative of its quadratic torus character. -/
theorem chiC_normOne_trace_sub_two (hp2 : p ≠ 2) (h₂ : Module.finrank (ZMod p) K = 2)
    {s : U} (hs : s ≠ 1) :
    chiC p (Algebra.trace (ZMod p) K (s.val : K) - 2) = -(normOneParity hp2 s : ℂ) := by
  let a := Algebra.trace (ZMod p) K (s.val : K) - 2
  let : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le hp2.symm⟩
  have hn := CharP.neg_one_ne_one K p
  have he := trace_sub_two_pow hp2 h₂ hs
  have ha : a ≠ 0 := by
    intro h
    change ((quadraticChar (ZMod p) a : ℤ) : K) = _ at he
    rw [h, MulChar.map_zero, Int.cast_zero] at he
    exact (neg_ne_zero.mpr (pow_ne_zero _ s.val.ne_zero)) he.symm
  change ((quadraticChar (ZMod p) a : ℤ) : ℂ) =
    -((if (s.val : K) ^ ((p + 1) / 2) = 1 then (1 : ℂˣ) else -1) : ℂˣ)
  change ((quadraticChar (ZMod p) a : ℤ) : K) = _ at he
  rcases quadraticChar_dichotomy ha with hc | hc <;>
    rcases half_pow_cases hp2 s with hv | hv <;>
    norm_num [hc, hv, hn, Ne.symm hn] at he
  all_goals norm_num [hc, hv, hn]

omit [Fintype K] [Algebra (ZMod p) K] in
/-- The nonsplit parity character is its own inverse. -/
theorem normOneParity_inv (hp2 : p ≠ 2) :
    (normOneParity (K := K) hp2)⁻¹ = normOneParity hp2 := by
  ext1 s
  change (if (s.val : K) ^ ((p+1)/2) = 1 then (1 : ℂˣ) else -1)⁻¹ =
    if (s.val : K) ^ ((p+1)/2) = 1 then 1 else -1
  split_ifs <;> simp

/-- The nonsplit parity character takes the value -1 on a generator. -/
theorem normOneParity_ne_one (hp2 : p ≠ 2) (h₂ : Module.finrank (ZMod p) K = 2) :
    normOneParity (K := K) hp2 ≠ 1 := by
  obtain ⟨s, hs⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic U)
  rw [normOneTorus_card h₂, ZMod.card] at hs
  have hn : (s.val : K) ^ ((p+1)/2) ≠ 1 := by
    intro h
    have hg : s ^ ((p+1)/2) = 1 := Subtype.ext (Units.ext h)
    have hdvd := orderOf_dvd_of_pow_eq_one hg
    rw [hs] at hdvd
    have hpos := hp.out.two_le
    have hle := Nat.le_of_dvd (show 0 < (p+1)/2 by omega) hdvd
    omega
  intro h
  have he := congrArg (fun f : U →* ℂˣ => (f s : ℂ)) h
  norm_num [normOneParity, hn] at he

noncomputable local instance traceTwoTorusFintype : Fintype U := Fintype.ofFinite _

omit [CharP K p] [Fintype K] [Algebra (ZMod p) K] in
private theorem unitChar_sum_zero (ψ : U →* ℂˣ) (hψ : ψ ≠ 1) : (∑ s : U, (ψ s : ℂ)) = 0 := by
  classical
  let φ := (Units.coeHom ℂ).comp ψ
  have hφ : φ ≠ 1 := fun h => hψ (MonoidHom.ext (fun s => Units.ext (DFunLike.congr_fun h s)))
  simpa [hφ, φ] using sum_hom_units φ

/-- The weighted column removed at the identity in eq:dl:trace2. -/
theorem normOne_weighted_trace_two (hp2 : p ≠ 2) (h₂ : Module.finrank (ZMod p) K = 2)
    {ψ : U →* ℂˣ} (hψ : ψ ≠ normOneParity hp2) :
    ∑ s : U, (ψ s : ℂ) * chiC p (Algebra.trace (ZMod p) K (s.val : K) - 2) = 1 := by
  let η := normOneParity (K := K) hp2
  have hνη : ψ * η ≠ 1 := by
    intro h
    apply hψ
    exact (eq_inv_of_mul_eq_one_left (a := ψ) (b := η) h).trans (normOneParity_inv hp2)
  have h_one : Algebra.trace (ZMod p) K (1 : K) = 2 := by
    simpa [h₂] using Algebra.trace_algebraMap (S := K) (1 : ZMod p)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : U))]
  have hterm (s : U) (hs : s ∈ (Finset.univ : Finset U).erase 1) :
      (ψ s : ℂ) * chiC p (Algebra.trace (ZMod p) K (s.val : K) - 2) = -((ψ * η) s : ℂ) := by
    rw [chiC_normOne_trace_sub_two hp2 h₂ (Finset.ne_of_mem_erase hs)]
    simp [η]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (by simp),
    unitChar_sum_zero _ hνη]
  simp [h_one, MulChar.map_zero]

/-- The row removed at the identity is χ(-1). -/
theorem normOne_trace_two_row (hp2 : p ≠ 2) (h₂ : Module.finrank (ZMod p) K = 2) :
    ∑ s : U, chiC p (2 - Algebra.trace (ZMod p) K (s.val : K)) = chiC p (-1) := by
  have h := normOne_weighted_trace_two hp2 h₂ (ψ := 1) (normOneParity_ne_one hp2 h₂).symm
  simp only [MonoidHom.one_apply, Units.val_one, one_mul] at h
  have term (s : U) : chiC p (2 - Algebra.trace (ZMod p) K (s.val : K)) =
      chiC p (-1) * chiC p (Algebra.trace (ZMod p) K (s.val : K) - 2) := by
    rw [← map_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun s _ => term s), ← Finset.mul_sum, h, mul_one]

omit [CharP K p] in
/-- Inversion of a torus element preserves its trace. -/
theorem normOne_trace_inv (h₂ : Module.finrank (ZMod p) K = 2) (s : U) :
    Algebra.trace (ZMod p) K ((s⁻¹).val : K) = Algebra.trace (ZMod p) K (s.val : K) := by
  apply (algebraMap (ZMod p) K).injective
  rw [normOne_algebraMap_trace h₂, normOne_algebraMap_trace h₂]
  simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val, inv_inv, add_comm]

omit [CharP K p] in
/-- Conjugating the nonsplit mode preserves its full double sum. -/
theorem normOneTraceSum_inv (h₂ : Module.finrank (ZMod p) K = 2) (ψ : U →* ℂˣ) :
    normOneTraceSum (chiC p) ψ⁻¹ = normOneTraceSum (chiC p) ψ := by
  unfold normOneTraceSum
  refine Fintype.sum_bijective Inv.inv (Equiv.inv _).bijective _ _ ?_
  intro s
  simp only [normOne_trace_inv h₂, MonoidHom.inv_apply, map_inv]

/-- Removing the identity row and column, including the zero intersection,
in the nonsplit character class pairing. -/
theorem normOne_truncated_trace (hp2 : p ≠ 2) (h₂ : Module.finrank (ZMod p) K = 2)
    {ψ : U →* ℂˣ} (hψ : ψ ≠ normOneParity hp2) :
    (∑ s ∈ (Finset.univ : Finset U).erase 1, (ψ s : ℂ) *
      ∑ t ∈ (Finset.univ : Finset U).erase 1,
        chiC p (Algebra.trace (ZMod p) K (s.val : K) - Algebra.trace (ZMod p) K (t.val : K))) =
      normOneTraceSum (chiC p) ψ - chiC p (-1) - 1 := by
  have h_one : Algebra.trace (ZMod p) K (1 : K) = 2 := by
    simpa [h₂] using Algebra.trace_algebraMap (S := K) (1 : ZMod p)
  have hmem := Finset.mem_univ (1 : U)
  simp_rw [Finset.mul_sum, Finset.sum_erase_eq_sub hmem]
  simp only [Finset.sum_sub_distrib, OneMemClass.coe_one, Units.val_one, map_one, one_mul, h_one,
    sub_self, MulChar.map_zero, sub_zero, normOne_weighted_trace_two hp2 h₂ hψ,
    normOne_trace_two_row hp2 h₂, normOneTraceSum]
  ring

/-- The normalized cuspidal class sum printed for Dν in Theorem `thm:dl:K`. -/
theorem normOne_cuspidal_class_sum (hp2 : p ≠ 2) (h₂ : Module.finrank (ZMod p) K = 2)
    {ν : U →* ℂˣ} (hν : ν ≠ 1) :
    (1 + chiC p (-1)) + (1/2 : ℂ) *
      ∑ s ∈ (Finset.univ : Finset U).erase 1,
        ((ν s : ℂ) + (ν⁻¹ s : ℂ)) * (normOneParity hp2 s : ℂ) *
          ∑ t ∈ (Finset.univ : Finset U).erase 1,
            chiC p (Algebra.trace (ZMod p) K (s.val : K) - Algebra.trace (ZMod p) K (t.val : K)) =
      normOneTraceSum (chiC p) (ν * normOneParity hp2) := by
  let η := normOneParity (K := K) hp2
  have hψ {φ : U →* ℂˣ} (hφ : φ ≠ 1) : φ * η ≠ η := by
    intro h
    apply hφ
    exact mul_right_cancel (b := η) (h.trans (one_mul η).symm)
  have e : (ν * η)⁻¹ = ν⁻¹ * η :=
    (mul_inv ν η).trans (congrArg (fun x => ν⁻¹ * x) (normOneParity_inv hp2))
  simp only [add_mul, Finset.sum_add_distrib, ← Units.val_mul, ← MonoidHom.mul_apply]
  rw [normOne_truncated_trace hp2 h₂ (hψ hν),
    normOne_truncated_trace hp2 h₂ (hψ ((inv_ne_one (a := ν)).mpr hν)), ← e, normOneTraceSum_inv h₂]
  ring

end Sarkozy.DLK
