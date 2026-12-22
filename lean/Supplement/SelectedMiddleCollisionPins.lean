module

public import Supplement.SelectedMiddleCollisionOverlap

/-! The nine physical coincidence substitutions of the F21 reference kernel.
The no-cross part retains the two half signs on the middle coordinate.
The other terms retain a free Paley character or the product of two free
characters. The higher-order overlap is bounded in the imported module. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Matrix Finset Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.NormBoundsPaper4
  Sarkozy.PartV Sarkozy.Labellings Sarkozy.SignedEstimates

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def hitPin (x y : Fin 3 → F) (i j : Fin 3) : ℝ := if x i = y j then 1 else 0

noncomputable def kSign (x : Fin 3 → F) : ℝ := quadraticChar F (x 2 - x 1)
noncomputable def hSign (x : Fin 3 → F) : ℝ := quadraticChar F (x 1 - x 0)

/-- The one-sided factors in each of the nine pin substitutions. -/
noncomputable def noCrossAt (x y : Fin 3 → F) : Fin 3 → Fin 3 → ℝ
  | 0,0 | 2,2 => 4
  | 0,1 => 1 + kSign y
  | 1,0 => 1 + kSign x
  | 1,2 => 1 + hSign x
  | 2,1 => 1 + hSign y
  | _,_ => 1

/-- The signed terms at each single pin. The middle pin retains the two-edge matching. -/
noncomputable def freeCrossAt (x y : Fin 3 → F) : Fin 3 → Fin 3 → ℝ
  | 0,0 | 2,2 => 0
  | 0,2 => chB x y
  | 2,0 => chA x y
  | 1,1 => chA x y + chB x y + chA x y * chB x y
  | 0,1 => (1+kSign y) * chB x y
  | 1,0 => (1+kSign x) * chA x y
  | 1,2 => (1+hSign x) * chB x y
  | 2,1 => (1+hSign y) * chA x y

/-- The bundled no-cross kernel on the two physical halves. -/
noncomputable def collisionNoCross (x y : Fin 3 → F) : ℝ :=
  ∑ i, ∑ j, hitPin x y i j * noCrossAt x y i j

/-- The free single-edge and matching terms from the nine physical pins. -/
noncomputable def collisionFreeCross (x y : Fin 3 → F) : ℝ :=
  ∑ i, ∑ j, hitPin x y i j * freeCrossAt x y i j

private theorem pin_decomp {x y : Fin 3 → F} (hx : HF x) (hy : HF y) (i j : Fin 3)
    (hh : x i = y j) :
    (1+chA x y) * (1+chB x y) = noCrossAt x y i j + freeCrossAt x y i j := by
  have A00 (h : x 0 = y 0) : chA x y = 1 := by simp [chA,h,hy.2]
  have B00 (h : x 0 = y 0) : chB x y = 1 := by simp [chB,←h,hx.2]
  have A22 (h : x 2 = y 2) : chA x y = 1 := by simp [chA,←h,hx.2]
  have B22 (h : x 2 = y 2) : chB x y = 1 := by simp [chB,h,hy.2]
  have A02 (h : x 0 = y 2) : chA x y = 0 := by simp [chA,h]
  have B20 (h : x 2 = y 0) : chB x y = 0 := by simp [chB,h]
  have A01 (h : x 0 = y 1) : chA x y = kSign y := by rw [chA,h,kSign]
  have B10 (h : x 1 = y 0) : chB x y = kSign x := by rw [chB,←h,kSign]
  have A12 (h : x 1 = y 2) : chA x y = hSign x := by rw [chA,←h,hSign]
  have B21 (h : x 2 = y 1) : chB x y = hSign y := by rw [chB,h,hSign]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hh ⊢
  · rw [A00 hh,B00 hh]; norm_num [noCrossAt,freeCrossAt]
  · rw [A01 hh]; simp [noCrossAt,freeCrossAt]; ring
  · rw [A02 hh]; simp [noCrossAt,freeCrossAt]
  · rw [B10 hh]; simp [noCrossAt,freeCrossAt]; ring
  · simp [noCrossAt,freeCrossAt]; ring
  · rw [A12 hh]; simp [noCrossAt,freeCrossAt]; ring
  · rw [B20 hh]; simp [noCrossAt,freeCrossAt]
  · rw [B21 hh]; simp [noCrossAt,freeCrossAt]; ring
  · rw [A22 hh,B22 hh]; norm_num [noCrossAt,freeCrossAt]

/-- On the support of the reference half law, all nine substitutions give this exact split. -/
theorem collisionSingles_eq {x y : Fin 3 → F} (hx : HF x) (hy : HF y) :
    collisionSingles x y = collisionNoCross x y + collisionFreeCross x y := by
  unfold collisionSingles coF collisionNoCross collisionFreeCross
  rw [sum_mul, ←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, ←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : x i = y j
  · simp only [hitPin,ite_eq_left hh,one_mul]
    exact pin_decomp hx hy i j hh
  · simp [hitPin,hh]

/-- The complete collision form is the no-cross bundle plus the signed cross terms,
minus the multiple-coincidence error. -/
theorem collision_form_identity (f g : (Fin 3 → F) → ℝ) :
    E2 Crem f g = E2 collisionNoCross f g + E2 collisionFreeCross f g -
      E2 collisionOverlap f g := by
  unfold E2
  rw [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : HF x <;> by_cases hy : HF y
  · rw [collisionOverlap,collisionSingles_eq hx hy]
    ring
  all_goals simp [hfI,hx,hy]

/-- The remaining single-pin estimate on the actual centered functions, after reserving the
proven multiple-coincidence cost. Both terms are on the explicit physical kernels above. -/
def SinglePinEstimate (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    ∀ (hne : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
      (f g : (Fin 3 → ZMod p) → ℝ),
      (m0 hne).weight ⬝ᵥ f = 0 → (m0 hne).weight ⬝ᵥ g = 0 →
      |E2 collisionNoCross f g + E2 collisionFreeCross f g| ≤
        (collisionPrice i * (p : ℝ)⁻¹ - 288 / ((p:ℝ)*(p-1)) / (1-e0 p)) *
          (√(mip (m0 hne).weight f f) * √(mip (m0 hne).weight g g))

/-- Reinsert the physical collision overlap at the certified price. -/
theorem collision_of_singlePin {i : Fin 33} (hs : SinglePinEstimate i) : SharpCollisionEstimate i := by
  intro p _ h3 hX hY hne f g hf hg
  have hXi : 2^24 ≤ pieceStart i := (_root_.Sarkozy.SignedDecomp.table_check i).1
  have hR : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h3' : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have h19 : 19 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hO := collisionOverlap_actual hne hR h3' h19 f g
  have hS := hs p h3 hX hY hne f g hf hg
  rw [ZMod.card] at hO ⊢
  rw [collision_form_identity]
  exact (abs_sub _ _).trans ((add_le_add hS hO).trans (le_of_eq (by ring)))

end Sarkozy.RecordInduction.VerifiedFold

namespace Sarkozy.RecordInduction.Selected

/-- Selected prime inputs after accounting for all simultaneous F21 coincidences. -/
structure SinglePinOperatorInputs : Prop where
  middleSingles : ∀ i, VerifiedFold.SinglePinEstimate i
  middleRootPrime : MiddleRoot.PrimeEstimates
  upperBands : UpperPrime.ActiveBandPrimeInputs

theorem SinglePinOperatorInputs.toCollision (h : SinglePinOperatorInputs) : CollisionOperatorInputs :=
  ⟨fun i => VerifiedFold.collision_of_singlePin (h.middleSingles i), h.middleRootPrime, h.upperBands⟩

end Sarkozy.RecordInduction.Selected
