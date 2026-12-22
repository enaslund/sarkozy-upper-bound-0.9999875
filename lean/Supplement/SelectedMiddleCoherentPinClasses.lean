module

public import Supplement.SelectedMiddleCoherentNonstarIdentity
public import Sarkozy.PartV.CoherentPinBounds

/-! The twenty surviving chamber pins on the physical old order. The input
half reverses the order of the three pairs. This calculation keeps the
two private pin orientations separate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.Extraction

/-- A uniform integer majorant for the weight on one collision of the
given physical input and output types. -/
def price (i j : Fin 6) : ℕ := if i∈balancedPair then if i=j then 316 else 242 else 505

private theorem pin_coverage : ∀ i j : Fin 6, collisionGamma G6 D20Z i j →
    ∃ k : Fin 20, (pinVertices k).1=chamberVertices true j ∧ (pinVertices k).2=chamberVertices false i ∧
      (![505,316,242] (pinClass k) : ℕ) ≤ price i j := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

noncomputable def weight (x y : Fin 6→ZMod p) := coherentWeight p dictionary39 (67/40) (1/100) (chamberConfiguration x y)

omit [Fact p.Prime] in
theorem unique_injective (x y : Fin 6→ZMod p) (hx : Function.Injective x) (hy : Function.Injective y)
    (i : Fin 6) (outside : ∀ l, l≠i → y l ∉ univ.image x) :
    Set.InjOn (chamberConfiguration x y) {v | v ≠ chamberVertices false i} := by
  intro a ha b hb eq
  rcases chamberVertices_cover a with ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
    rcases chamberVertices_cover b with ⟨l,rfl⟩ | ⟨l,rfl⟩
  · exact congrArg _ (hx (by simpa only [chamberConfiguration,join_chamber_left] using eq))
  · have h : x k=y l := by simpa only [chamberConfiguration,join_chamber_left,join_chamber_right] using eq
    exact False.elim (outside l (fun e => hb (congrArg _ e)) (h ▸ mem_image_of_mem x (mem_univ k)))
  · have h : y k=x l := by simpa only [chamberConfiguration,join_chamber_left,join_chamber_right] using eq
    exact False.elim (outside k (fun e => ha (congrArg _ e)) (h.symm ▸ mem_image_of_mem x (mem_univ l)))
  · exact congrArg _ (hy (by simpa only [chamberConfiguration,join_chamber_right] using eq))

private theorem weight_ceiling (hp : 2^45≤p) (k : Fin 3) :
    eta+(1+t*((pinLeading k:ℝ)+(pinTail k:ℝ)/Real.sqrt p))^2 ≤ (![505,316,242] k : ℕ) := by
  have r0 : 0 ≤ rad p := rad_pos.le
  have rs := rad_small hp
  simp only [div_eq_mul_inv]
  change eta+(1+t*((pinLeading k:ℝ)+(pinTail k:ℝ)*rad p))^2 ≤ _
  fin_cases k <;> norm_num [pinLeading,pinTail,eta,t]
  all_goals
    have rr := mul_le_mul_of_nonneg_right rs r0
    nlinarith only [r0,rs,rr]

theorem single_weight (hp : 2^45≤p) (w : WeilBound (ZMod p)) (x y : Fin 6→ZMod p)
    (hx : Function.Injective x) (hy : Function.Injective y) (i j : Fin 6) (survive : collisionGamma G6 D20Z i j)
    (hit : y i=x j) (outside : ∀ l,l≠i → y l ∉ univ.image x) : weight x y ≤ (price i j:ℝ) := by
  obtain ⟨k,kl,kr,hpK⟩ := pin_coverage i j survive
  have hi := unique_injective x y hx hy i outside
  rw [←kr] at hi
  have heq : chamberConfiguration x y (pinVertices k).2=chamberConfiguration x y (pinVertices k).1 := by
    rw [kr,kl,chamberConfiguration,join_chamber_right,join_chamber_left]; exact hit
  have h := (dictionary39_single_pin_weight w k (chamberConfiguration x y) heq hi (67/40) (1/100)).2
  have lift : (![505,316,242] (pinClass k):ℕ) ≤ (price i j:ℝ) := by exact_mod_cast hpK
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,abs_of_pos (show (0:ℝ)<67/40 by norm_num)] at h
  exact h.trans ((weight_ceiling hp (pinClass k)).trans lift)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
