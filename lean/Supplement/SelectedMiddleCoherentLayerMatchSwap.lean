module

public import Supplement.SelectedMiddleCoherentLayerMatchAuxiliary
public import Supplement.SelectedMiddleCoherentLayerMatchMasks

/-! Turning the directed rectangle around multiplies its character monomial
by a scalar of absolute value at most one. The trace inner product is
symmetric, so either orientation of the certified matching can be used. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap
open Sarkozy.SpectralC.TwoLabel (fieldLaw)

variable {p : ℕ} [Fact p.Prime]
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def flipSign (p : ℕ) [Fact p.Prime] (E : I→I→Bool) : ℝ :=
  ∏ i,∏ j,if E i j then chi (-1:ZMod p) else 1

omit [DecidableEq I] in
theorem flipSign_abs (E : I→I→Bool) : |flipSign p E|≤1 := by
  unfold flipSign
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _=>abs_nonneg _);intro i _
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _=>abs_nonneg _);intro j _
  split
  · exact abs_chi_le_one _
  · norm_num

omit [DecidableEq I] in
theorem traced_swap (E : I→I→Bool) (L R : I→Bool) (x y : I→ZMod p) :
    traced E L R x y = flipSign p E*traced (fun j i=>E i j) R L y x := by
  have a (i j) : (if E i j then chi (y j-x i) else 1) =
      (if E i j then chi (-1:ZMod p) else 1)*(if E i j then chi (x i-y j) else 1) := by
    split
    · rw [←chi_mul]
      exact congrArg chi ((neg_sub (x i) (y j)).symm.trans (neg_one_mul (x i-y j)).symm)
    · simp
  have eq : graph E x y = flipSign p E*graph (fun j i=>E i j) y x := by
    unfold graph flipSign
    simp_rw [a,prod_mul_distrib]
    congr 1
    rw [prod_comm]
  rw [traced,traced,eq,ip_comm (fieldLaw p),mul_assoc]

theorem bound_of_reverse (E : I→I→Bool) (L R : I→Bool) {c : ℝ}
    (h : Bound (cube p I) (cube p I) (traced (fun j i=>E i j) R L) c) : Bound (cube p I) (cube p I) (traced E L R) c := by
  let μ := cube p I
  intro f g
  have e : kernelForm μ μ (traced E L R) f g=flipSign p E * kernelForm μ μ (traced (fun j i=>E i j) R L) g f := by
    simp only [kernelForm,LinearMap.mk₂_apply,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro y _
    apply sum_congr rfl;intro x _
    rw [traced_swap E L R]
    ring
  rw [e,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (flipSign_abs E)).trans
  exact (h g f).trans_eq (by ring)

theorem extend_mono {I' J' : Type*} {E D : I'→J'→Bool} (L : I'→Bool) (le : ∀ i j,E i j=true → D i j=true)
    (i : I') (j : Option J') : extend E L i j=true → extend D L i j=true := by
  cases j with
  | none => exact id
  | some j => exact le i j

omit [Fintype I] [DecidableEq I] in
theorem transpose_mono {E D : I→I→Bool} (b : Bool) (le : ∀ i j,E i j=true → D i j=true)
    (i j : I) : transpose b E i j=true → transpose b D i j=true := by cases b <;> first | exact le i j | exact le j i

theorem nonstar_bound (hp : p≠2) (M : Finset (Fin 12)) (e f : Fin 12) (he : e∈M) (hf : f∈M)
    (sl : (codeEdge e).1≠(codeEdge f).1) (sr : (codeEdge e).2≠(codeEdge f).2)
    (sc : PartV.CoherentDictionary.Support × ℚ) (hs : sc∈PartV.CoherentDictionary.dictionary39) :
    Bound (cube p (Fin 6)) (cube p (Fin 6)) (traced (mask M) (halfFeature false sc.1) (halfFeature true sc.1)) ((Real.sqrt p)⁻¹^3) := by
  obtain ⟨w,hw⟩ := find_matching sc hs e f sl sr
  obtain ⟨hl,hr,hd,ht⟩ := hw
  let b := reverseSide w
  let l : Fin 3 ↪ Fin 6 := ⟨left w e f,hl⟩
  let r : Fin 3 ↪ Option (Fin 6) := ⟨right w e f,hr⟩
  have ba := augmented_bound hp (transpose b (mask M)) (halfFeature b sc.1) (halfFeature (!b) sc.1) l r
    (fun i=>extend_mono _ (transpose_mono b (fun _ _ h=>mask_of_picked he hf h)) _ _ (hd i))
    (fun i j h=>ht i j (extend_mono _ (transpose_mono b (fun _ _ h'=>mask_le_full h')) _ _ h))
  cases hb : b
  · simpa only [hb,transpose,Bool.false_eq_true,ite_false,Bool.not_false] using ba
  · apply bound_of_reverse
    simpa only [hb,transpose,ite_true,Bool.not_true] using ba

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
