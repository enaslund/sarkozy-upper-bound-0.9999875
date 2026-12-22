module

public import Supplement.SelectedUpperRowPathData
public import Sarkozy.JointRows.PinnedCoordinateMeans

/-! The singleton capacities and character means on the actual three path
coordinates. The free coordinate has no old pin and each outside
coordinate has one, so the character-sum numerator is bounded uniformly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.Labellings Sarkozy.JointRows Sarkozy.JointRows.StarOps
variable {p : ℕ} [Fact p.Prime]
def pins (i : Fin 3) : ℕ := if i=1 then 0 else 1
def pin (b : Y p) (i : Fin 3) (_ : Fin (pins i)) : ZMod p := if i=0 then b 2 else b 0
def orientation (i : Fin 3) (_ : Fin (pins i)) : ℤ := if i=0 then -1 else 1

theorem pin_set (h3 : p%4=3) (b : Y p) (i : Fin 3) :
    allowed b i=admissible (pin b i) (orientation i) (M b) := by
  ext x
  fin_cases i
  · change x∈source b ↔ x∈admissible (pin b 0) (orientation 0) (M b)
    simp only [source,admissible,mem_filter,mem_univ,true_and]
    change (x∉M b ∧ quadraticChar (ZMod p) (b 2-x)=1) ↔ x∉M b ∧ ∀ _ : Fin 1,quadraticChar (ZMod p) (x-b 2)= -1
    rw [chi_rev h3 x (b 2),forall_const]
    apply and_congr_right
    intro _
    omega
  · change x∈(M b)ᶜ ↔ x∈admissible (pin b 1) (orientation 1) (M b)
    simp [admissible,pins]
  · change x∈sink b ↔ x∈admissible (pin b 2) (orientation 2) (M b)
    simp [sink,admissible,pin,orientation,pins]

omit [Fact p.Prime] in
private theorem uniform_inputs (b : Y p) (i : Fin 3) :
    Function.Injective (pin b i) ∧ (∀ j,orientation i j=1 ∨ orientation i j= -1) ∧
      ∀ j,pin b i j∈M b := by
  refine ⟨?_,fun _=>by unfold orientation;split <;> simp,fun _=>?_⟩
  · intro a d _
    have ix := a.isLt
    have dx := d.isLt
    apply Fin.ext
    simp only [pins] at ix dx
    split at ix <;> rename_i h <;> simp only [h,ite_false,ite_true] at dx <;> omega
  · unfold pin
    split <;> exact mem_image_of_mem _ (mem_univ _)

theorem coordinate_card (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (i : Fin 3) :
    (if i=1 then (p:ℝ)-4 else p/2-4)≤(allowed b i).card := by
  obtain ⟨hi,hs,hm⟩ := uniform_inputs b i
  have h := extension_bounds W (pin b i) hi (orientation i) hs (M b) hm
  rw [←pin_set h3] at h
  have cm : ((M b).card:ℝ)≤3 := by exact_mod_cast card_middle b
  fin_cases i <;> norm_num [pins,gradedA,gradedB,ZMod.card] at h ⊢ <;> linarith

theorem coordinate_density (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (i : Fin 3) (t : ZMod p) :
    (coord hp h3 W b i).weight t ≤ (((if i=1 then 1001/1000 else 1415/1000 : ℚ):ℝ)^2)/(p:ℝ) := by
  have card := coordinate_card h3 W b i
  have hp' : (10:ℝ)^14≤p := by exact_mod_cast hp
  have pos : (0:ℝ)<(allowed b i).card := Nat.cast_pos.mpr (card_pos.mpr (allowed_nonempty hp h3 W b i))
  change (if t∈allowed b i then ((allowed b i).card:ℝ)⁻¹ else 0)≤_
  split
  · rw [←one_div,div_le_div_iff₀ pos (by linarith : (0:ℝ)<p)]
    by_cases he : i=1 <;> simp [he] at card ⊢ <;> linarith
  · positivity

private theorem sum_bound (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (i : Fin 3) (t : ZMod p) (ht : t∉M b) :
    |((∑ x∈allowed b i,quadraticChar (ZMod p) (x-t):ℤ):ℝ)|≤10 := by
  obtain ⟨hi,hs,hm⟩ := uniform_inputs b i
  have h := character_admissible_bound W (pin b i) hi (orientation i) hs (M b) hm t
    (fun j he=>ht (he.symm ▸ hm j))
  rw [←pin_set h3] at h
  have cm : ((M b).card:ℝ)≤3 := by exact_mod_cast card_middle b
  fin_cases i <;> norm_num [pins,gradedA,gradedB,ZMod.card,softCountError] at h ⊢ <;> linarith

theorem coordinate_mean (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (i j : Fin 3) (t : ZMod p)
    (ht : (coord hp h3 W b i).weight t≠0) : |mchi (coord hp h3 W b j) t|≤100/(p:ℝ) := by
  have hm : t∈allowed b i := by
    by_contra h
    exact ht (by simp [coord,Coll.unifOn,h])
  have no : t∉M b := by
    fin_cases i
    · exact (mem_filter.mp (show t∈source b from hm)).2.1
    · exact mem_compl.mp (show t∈(M b)ᶜ from hm)
    · exact (mem_filter.mp (show t∈sink b from hm)).2.1
  have card := coordinate_card h3 W b j
  have pp : (10:ℝ)^14≤p := by exact_mod_cast hp
  have h := PinCoordinate.mchi_unifOn_le _ (allowed_nonempty hp h3 W b j) t
  apply h.trans
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (allowed_nonempty hp h3 W b j))) (by linarith : (0:ℝ)<p)]
  have absSum := mul_le_mul_of_nonneg_right (sum_bound h3 W b j t no) (Nat.cast_nonneg p : (0:ℝ)≤p)
  split at card <;> linarith

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
