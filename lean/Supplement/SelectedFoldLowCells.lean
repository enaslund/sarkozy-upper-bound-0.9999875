module

public import Supplement.SelectedUpperRowTwinMatchTailVerified
public import Supplement.SelectedUpperRowPinnedCharacterPair

/-! Only the first and last twin pairs of the six-site matching graph have
cross edges. Each charged pair sees one two-pin cell of the opposite object. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.FiveType
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]
def site (s : Bool) (j : Fin 2) : Fin 6 := if s then ⟨4+j.val,by omega⟩ else ⟨j.val,by omega⟩
def orient (s : Bool) : ℤ := if s then 1 else -1
def leaves (s : Bool) : Finset (Fin 6) := {site s 0,site s 1}
abbrev Q (b : Flat p) (s : Bool) := A b (site s 0)
abbrev y (b : Flat p) (s : Bool) (i : Fin 2) := b (site (!s) i)
abbrev region (b : Flat p) := Q b false ∪ Q b true
abbrev w (p : ℕ) [Fact p.Prime] (s : Bool) : ℤ := quadraticChar (ZMod p) (orient s:ZMod p)

theorem choices : ∀T∈MatchTail.J,∃d,T=leaves d := by decide +kernel
theorem site_inj : ∀s,Function.Injective (site s) := by decide
omit [Fact p.Prime] in
theorem weights (b : Flat p) (hb : Function.Injective b) (s : Bool) (j : Fin 2) (v : ZMod p) :
    pins b (site s j) v=(if v=y b s 0 ∨ v=y b s 1 then orient s else 0) := by
  by_cases m : v∈M b
  · obtain ⟨i,_,rfl⟩ := mem_image.mp m
    simp only [pins,LayerFold.Exterior.extra_at b hb,y,hb.eq_iff]
    exact (by decide +kernel : ∀s j i,pinSign i (site s j)=(if i=site (!s) 0 ∨ i=site (!s) 1 then orient s else 0)) s j i
  have no (k : Fin 2) : v≠y b s k := fun h=>m (h ▸ mem_image_of_mem _ (mem_univ (site (!s) k)))
  rw [ite_eq_right (not_or.mpr ⟨no 0,no 1⟩)]
  exact LayerFold.Exterior.extra_off _ _ _ m

theorem same (b : Flat p) (hb : Function.Injective b) (s : Bool) (i : Fin 2) : A b (site s i)=Q b s := by
  have eq : pins b (site s i)=pins b (site s 0) := funext fun t=>(weights b hb s i t).trans (weights b hb s 0 t).symm
  ext t;simp only [Q,A,pinAllowed,mem_filter,mem_univ,true_and,eq]

theorem outside {b : Flat p} {t : ZMod p} (ht : t∈region b) : t∉M b := by
  rcases mem_union.mp ht with e|e <;> exact (mem_filter.mp e).2.1

theorem cell_cond (b : Flat p) (hb : Function.Injective b) (s : Bool) :
    Q b s=univ.filter (fun x=>x∉M b ∧ ∀j,quadraticChar (ZMod p) ((orient s:ZMod p)*(x-y b s j))=1) := by
  ext x
  simp only [Q,A,pinAllowed,mem_filter,mem_univ,true_and,and_congr_right_iff]
  intro _
  constructor
  · intro h k
    have eq : pins b (site s 0) (y b s k)=orient s := by rw [weights b hb,ite_eq_left (by fin_cases k <;> simp)]
    simpa only [eq] using h _ (show pins b (site s 0) (y b s k)≠0 by rw [eq];cases s <;> decide)
  · intro h v ne
    rw [weights b hb] at ne ⊢
    split
    next yes =>
      rcases yes with rfl|rfl
      · exact h 0
      · exact h 1
    next no => exact (ne (ite_eq_right no)).elim

theorem pm (s : Bool) : w p s=1 ∨ w p s= -1 :=
  pin_char_pm (by cases s <;> decide : orient s=1 ∨ orient s= -1)

theorem cell_adm (b : Flat p) (hb : Function.Injective b) (s : Bool) :
    Q b s=admissible (y b s) (fun _=>w p s) (M b) := by
  rw [cell_cond b hb s];ext x
  simp only [admissible,mem_filter,mem_univ,true_and,and_congr_right_iff]
  intro _
  exact forall_congr' fun j=>pin_cond_iff (by cases s <;> decide : orient s=1 ∨ orient s= -1) (x-y b s j)

theorem mean (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (i : Fin 6)
    (t : ZMod p) (out : t∉M b) : |mchi (sites hp W hb i) t|≤3*(√(p:ℝ))⁻¹ := by
  let R := √(p:ℝ)
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have floor : (10:ℝ)^7≤R := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num at big ⊢;exact big)
  have pos : 0<R := by linarith only [floor]
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have old := (abs_le.mp (old_counts W hb i)).1
  have h := mean_scaled_numerator W hb i t out
  let d := pinCount (pins b) i
  have cc : 0<((A b i).card:ℝ) := Nat.cast_pos.mpr (positive hp W hb i).card_pos
  apply (PinCoordinate.mchi_unifOn_le _ _ _).trans
  rw [div_le_iff₀ cc,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ pos]
  apply (le_of_mul_le_mul_left (a:=(2:ℝ)^d) _ (pow_pos (by norm_num) _))
  simp only [Int.cast_sum] at h ⊢
  change (2:ℝ)^d*(_ : ℝ)≤2*R+28 at h
  change -25≤(2:ℝ)^d*(_ : ℝ)-(p:ℝ) at old
  nlinarith only [mul_le_mul_of_nonneg_right h pos.le,old,sq,mul_le_mul_of_nonneg_right floor pos.le,floor]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
