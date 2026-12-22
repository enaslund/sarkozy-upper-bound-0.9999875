module

public import Supplement.SelectedCurvePoints

/-! The inversion in the proof of the moving-family lemma in §15. It turns
each smooth fibre trace into a quadratic twist of a trace with an even
number of fixed roots. -/
@[expose] public section

namespace Sarkozy.Target.MovingTrace
open Finset Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def invertedRoots (S : Finset K) (a : K) : Finset K :=
  (S.erase a).image fun b => (b - a)⁻¹

theorem invertedRoots_card {S : Finset K} {a : K} (ha : a ∈ S) :
    (invertedRoots S a).card = S.card - 1 := by
  unfold invertedRoots
  rw [card_image_of_injective _ (fun x y h => sub_left_inj.mp (inv_injective h)),card_erase_of_mem ha]

theorem inverted_smooth {S : Finset K} {x a : K} (hx : x ∉ S) : (x-a)⁻¹ ∉ invertedRoots S a := by
  intro hy
  obtain ⟨b,hb,he⟩ := mem_image.mp hy
  have h : b = x := sub_left_inj.mp (inv_injective he)
  exact hx (h ▸ mem_of_mem_erase hb)

theorem fibreTrace_smooth (hp : p ≠ 2) {S : Finset K} {x : K} (hx : x ∉ S) :
    fibreTrace S x = -((rootSum (insert x S) : ℤ) : ℂ) - (if Odd S.card then 1 else 0) := by
  have raw : rootSum (insert x S) = ∑ y, quadraticChar K ((∏ b ∈ S, (y-b)) * (y-x)) := by
    simp [rootSum,prod_insert hx,mul_comm]
  unfold fibreTrace
  rw [fibre_trace hp,tau,← raw]
  have hc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ‹Fact p.Prime›.out.ne_zero
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- Character-level form of the ramified change of coordinate. The scalar
includes the leading coefficient of the nonmonic transformed polynomial. -/
theorem odd_fibre_inversion (hp : p ≠ 2) {S : Finset K} {a x : K}
    (ha : a ∈ S) (hx : x ∉ S) (hs : Odd S.card) :
    fibreTrace S x =
      (quadraticChar K ((a-x) * ∏ b ∈ S.erase a, (a-b)) : ℂ) *
        fibreTrace (invertedRoots S a) (x-a)⁻¹ := by
  have hxa : a ≠ x := by rintro rfl; exact hx ha
  have he : Even (insert x S).card := by rw [card_insert_of_notMem hx]; exact hs.add_one
  have hi := (rootSum_even_add_one (mem_insert_of_mem ha : a ∈ insert x S) he).1
  rw [erase_insert_of_ne hxa.symm,image_insert,prod_insert (fun h => hx (mem_of_mem_erase h))] at hi
  have hn : ¬ Odd (invertedRoots S a).card := by
    rw [invertedRoots_card ha]
    obtain ⟨k,hk⟩ := hs
    rintro ⟨m,hm⟩
    omega
  rw [fibreTrace_smooth hp hx,fibreTrace_smooth hp (inverted_smooth hx),ite_eq_left hs,ite_eq_right hn,sub_zero]
  have hc : ((rootSum (insert x S) : ℤ) : ℂ) + 1 =
      (quadraticChar K ((a-x) * ∏ b ∈ S.erase a, (a-b)) : ℂ) *
      (rootSum (insert (x-a)⁻¹ (invertedRoots S a)) : ℤ) := by exact_mod_cast hi
  linear_combination -hc

def evenRoots (S : Finset K) (a : K) : Finset K := if Odd S.card then invertedRoots S a else S

theorem evenRoots_rank {S : Finset K} {a : K} (ha : a ∈ S) : (evenRoots S a).card = gam S.card := by
  unfold evenRoots gam
  split_ifs with h
  · rw [invertedRoots_card ha]; obtain ⟨k,hk⟩ := h; omega
  · have := Nat.even_or_odd S.card; obtain ⟨k,hk⟩ := this.resolve_right h; omega

noncomputable def evenSource (S : Finset K) (a x : K) : ℂ :=
  if Odd S.card then
    (quadraticChar K ((a-x) * ∏ b ∈ S.erase a, (a-b)) : ℂ) * fibreTrace (evenRoots S a) (x-a)⁻¹
  else fibreTrace (evenRoots S a) x

theorem evenSource_eq (hp : p ≠ 2) {S : Finset K} {a x : K} (ha : a ∈ S) (hx : x ∉ S) :
    evenSource S a x = fibreTrace S x := by
  by_cases h : Odd S.card
  · simpa [evenSource,evenRoots,h] using (odd_fibre_inversion hp ha hx h).symm
  · simp [evenSource,evenRoots,h]

end Sarkozy.Target.MovingTrace
