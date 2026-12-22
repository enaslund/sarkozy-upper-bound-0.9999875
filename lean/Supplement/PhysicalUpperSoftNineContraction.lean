module

public import Supplement.PhysicalUpperSoftNineCenteredTransport

/-! Conditional expectation on the actual raw support contracts the right
invariant subspace by the price obtained after removing the complete star. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.UpperComparison Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

private theorem ext_left {X : Type*} [Fintype X] (ν : FiniteLaw (X × X)) (m : FiniteLaw X)
    (s : LE.PairSymmetry ν m) (f : SX ν → ℝ) (hf : f∈LE.leftSpace ν m) (x : X) :
    extX ν f (s.left x)=extX ν f x := by
  by_cases hx : mX ν x=0
  · simp [extX,OneWayData.mX_inv s.left s.right s.pair x,hx]
  · have hs : mX ν (s.left x)≠0 := (OneWayData.mX_inv s.left s.right s.pair x) ▸ hx
    have b := hf.2 s ⟨x,hx⟩
    change f ⟨s.left x,hs⟩=f ⟨x,hx⟩ at b
    simpa only [extX,dite_eq_left hx,dite_eq_left hs] using b

private theorem ext_right {X : Type*} [Fintype X] (ν : FiniteLaw (X × X)) (m : FiniteLaw X)
    (s : LE.PairSymmetry ν m) (g : SY ν → ℝ) (hg : g∈LE.rightSpace ν m) (x : X) :
    extY ν g (s.right x)=extY ν g x := by
  by_cases hx : mY ν x=0
  · simp [extY,OneWayData.mY_inv s.left s.right s.pair x,hx]
  · have hs : mY ν (s.right x)≠0 := (OneWayData.mY_inv s.left s.right s.pair x) ▸ hx
    have b := hg.2 s ⟨x,hx⟩
    change g ⟨s.right x,hs⟩=g ⟨x,hx⟩ at b
    simpa only [extY,dite_eq_left hx,dite_eq_left hs] using b

noncomputable def translation (w : Target.Weil) (hp : 2^47≤p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (c : ZMod p) : LE.PairSymmetry (rawPair hn φ w hp) (oldMarginal hn₂) where
  left := LE.shift c
  right := LE.shift c
  pair := raw_shift hn φ w hp c
  old_left := old_shift hn₂ c
  old_right := old_shift hn₂ c

theorem physical_contraction (hp : 2^47≤p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) :
    let ν := rawPair hn φ w hp
    ∀ g ∈ LE.rightSpace ν (oldMarginal hn₂),nrm (resX ν) (condA ν g)≤ invPrice p k*nrm (resY ν) g := by
  intro ν
  let m := oldMarginal hn₂
  intro g hg
  let f := condA ν g
  have hf : f∈LE.leftSpace ν m := LE.condA_invariantSpace g hg
  have left : ShiftInvariant (pull (extX ν f)) := fun c x =>
    ext_left ν m (translation w hp hn hn₂ φ c) f hf ((reader p k).symm x)
  have right : ShiftInvariant (pull (extY ν g)) := fun c x =>
    ext_right ν m (translation w hp hn hn₂ φ c) g hg ((reader p k).symm x)
  have b := (physical_new_correlation hp h3 w h4 hn hn₂ φ changed (extX ν f) (extY ν g)
    ((margX_expect_extX ν f).trans hf.1) ((margY_expect_extY ν g).trans hg.1)).2 left right
  have eq : ν.expect (fun z => extX ν f z.1*extY ν g z.2)=nrm (resX ν) f^2 := by
    rw [←resP_expect ν (fun z => extX ν f z.1*extY ν g z.2)]
    simp only [extX_val,extY_val]
    rw [resP_condA,nrm_sq_eq]
  rw [eq,abs_of_nonneg (sq_nonneg _),nrm_margX_extX,nrm_margY_extY] at b
  obtain ⟨_,d,_⟩ := physical_weight_bounds hp h3 w h4 hn hn₂ φ changed
  have e := channel_errors hp k true
  change massError p (newTraceTable k) (newRestPrice k)≤1/500000 at e
  have den : 0<1-massError p (newTraceTable k) (newRestPrice k) := by linarith
  have hnrm : 0≤ invPrice p k := by unfold invPrice; positivity
  rcases (nrm_nonneg (resX ν) f).eq_or_lt with zero|pos
  · change nrm (resX ν) f≤_
    rw [←zero]
    exact mul_nonneg hnrm (nrm_nonneg ..)
  · apply le_of_mul_le_mul_right (a:=nrm (resX ν) f) _ pos
    nlinarith only [b]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
