module

public import Supplement.SelectedMiddleCoherentColumnData

/-! Exact transport of the integer Walsh-column certificate to the physical
quadratic characters and their auxiliary field average. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion.CharacterColumns
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap
open Sarkozy.SpectralC Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
variable {p : ℕ} [Fact p.Prime]

noncomputable def phase (S : HalfSupport) (x : Full p) (z : ZMod p) := StarMatrix.psi S z (labels x)
noncomputable def coefficient (c : HalfSupport × List (HalfSupport × ℤ)) (x : Full p) (z : ZMod p) :=
  (c.2.map fun s => (s.2:ℝ)*phase s.1 x z).sum

private noncomputable def digit (y : ZMod p) : Fin 3 :=
  if quadraticChar (ZMod p) y = -1 then 0 else if quadraticChar (ZMod p) y = 1 then 2 else 1

private theorem digit_value (y : ZMod p) : (signValue (digit y):ℝ)=chiRe y := by
  by_cases hy : y=0
  · subst y; simp [digit,signValue,chiRe]
  · rcases quadraticChar_dichotomy hy with h|h <;> norm_num [digit,signValue,chiRe,h]

theorem left_sq (x : Full p) (z : ZMod p) : (columns.map fun c => coefficient c x z ^ 2).sum ≤ 59 := by
  let a := fun i => digit (z-labels x i)
  have e (S : HalfSupport) : ((∏ i∈S,signValue (a i):ℤ):ℝ)=phase S x z := by
    simp only [Int.cast_prod,a,digit_value,phase,StarMatrix.psi]
  have v (c : HalfSupport × List (HalfSupport×ℤ)) : ((intCoefficient a c.2):ℝ)=coefficient c x z := by
    simp only [intCoefficient,coefficient,Int.cast_list_sum,List.map_map,Function.comp_def,Int.cast_mul,e]
  have b : ((columns.map (fun c => intCoefficient a c.2^2)).sum:ℝ) ≤ 59 := by exact_mod_cast column_squares a
  simpa only [Int.cast_list_sum,List.map_map,Function.comp_def,Int.cast_pow,v] using b

theorem right_sq (x : Full p) (z : ZMod p) : (columns.map fun c => phase c.1 x z ^ 2).sum ≤ 15 := by
  calc _ ≤ (columns.map fun _ => (1:ℝ)).sum := by
         apply List.sum_le_sum; intro c _
         exact (sq_le_one_iff_abs_le_one _).mpr (abs_prod_chiRe_le c.1 (labels x) z)
       _ = _ := by simp only [List.map_const',List.sum_replicate,column_count]; norm_num

theorem expect_list {X I : Type*} [Fintype X] (μ : FiniteLaw X) (l : List I) (F : I→X→ℝ) :
    μ.expect (fun x => (l.map (fun a => F a x)).sum)=(l.map fun a => μ.expect (F a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,FiniteLaw.expect_add,ih]

theorem chamber_phase (S : Support) (x y : Full p) :
    chamberTrace S x y=ip (fieldLaw p) (phase (chamberSupport true S) x) (phase (chamberSupport false S) y) := by
  rw [chamberTrace_core]
  have e (s : Bool) (w : Full p) : phase (chamberSupport s S) w=feature s S w := by
    funext z
    exact psi_emb _ z w.1.val ![w.2.val.1,w.2.val.2]
  rw [e,e]; rfl

theorem column_score (x y : Full p) : H x y =
    (Real.sqrt p/15)*(columns.map (fun c => ip (fieldLaw p) (coefficient c x) (phase c.1 y))).sum := by
  let value := fun (q : HalfSupport×HalfSupport×ℚ) => (q.2.2:ℝ)*ip (fieldLaw p) (phase q.1 x) (phase q.2.1 y)
  have perm := (physical_supports.map value).sum_eq
  simp only [List.map_map,Function.comp_def, sum_flatMap_map] at perm
  change Real.sqrt p*(dictionary39.map (fun sc => (sc.2:ℝ)*chamberTrace sc.1 x y)).sum=_
  simp_rw [chamber_phase]
  change Real.sqrt p*(dictionary39.map (fun sc => value (chamberSupport true sc.1,chamberSupport false sc.1,sc.2))).sum=_
  rw [perm,div_eq_mul_inv,mul_assoc]
  congr 1
  rw [←List.sum_map_mul_left]
  apply congrArg List.sum; apply List.map_congr_left; intro c _
  simp only [value,Recentering.ip,coefficient,←List.sum_map_mul_right,expect_list,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
  rw [←List.sum_map_mul_left]
  apply congrArg List.sum; apply List.map_congr_left; intro t _
  simp only [mul_assoc,FiniteLaw.expect_const_mul]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion.CharacterColumns
