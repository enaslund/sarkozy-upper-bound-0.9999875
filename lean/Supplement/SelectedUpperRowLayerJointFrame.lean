module

public import Supplement.SelectedUpperRowLayerJointFrameCoordinates
public import Supplement.SelectedUpperRowLayerJointSchur
public import Supplement.SelectedUpperRowLayerJointTail

/-! The remaining analytic inequality concerns only individual arm feature
energies. The phase and all coupled pin-dependent Schur gates are proved. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Matrix Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
open LayerCycles (Y)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

def oddRank : Fin 3→Fin 3 := ![0,2,1]

private theorem active_members (a : Fin 2→Fin 3) (l : Fin 2) :
    index (.inl (l,a l))∈supports (a 0) (oddRank (a 1)) ∧
    index (.inr (l,a l))∈supports (a 0) (oddRank (a 1)) :=
  (by decide +kernel : ∀ (a : Fin 2→Fin 3) (l : Fin 2),index (.inl (l,a l))∈supports (a 0) (oddRank (a 1)) ∧
    index (.inr (l,a l))∈supports (a 0) (oddRank (a 1))) a l

theorem observed_support (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (b : Y p) (hb : Function.Injective (unc b)) (f g : (I→ZMod p)→ℝ) (t : ZMod p) :
    ∃a d : Fin 3,∀ i,i∉supports a d → observed (coord hp h3 W b hb) f g t i=0 := by
  obtain ⟨a,ha⟩ := disjoint_support hp h3 W b hb t
  refine ⟨a 0,oddRank (a 1),?_⟩
  intro i hi
  obtain ⟨x,rfl⟩ := index.surjective i
  simp only [observed,Equiv.symm_apply_apply]
  rcases x with ⟨l,j⟩|⟨l,j⟩
  · have ne : j≠a l := fun h=>hi (h ▸ (active_members a l).1)
    exact ustar_zero _ _ _ _ _ (ha l j ne)
  · have ne : j≠a l := fun h=>hi (h ▸ (active_members a l).2)
    exact ustar_zero _ _ _ _ _ (ha l j ne)

def FrameBound (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) : Prop :=
  let ν := coord hp h3 W b hb
  let lam := blockLaw ν
  let μ := FiniteLaw.uniform (ZMod p)
  ∀ x : EuclideanSpace ℝ ((I→ZMod p) ⊕ (I→ZMod p)),
    let f := cen lam (Restrict.dewL lam x)
    let g := cen lam (Restrict.dewR lam x)
    let u := observed ν f g
    let v := armTest ν f g
    μ.expect (fun t=>u t ⬝ᵥ u t+armEnergy (v t))≤‖x‖^2

theorem features_of_frame (validated : ∀a b x,0≤Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD.form (gate a b) x) (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (b : Y p) (hb : Function.Injective (unc b)) (frame : FrameBound hp h3 W b hb) :
    FeatureLower hp h3 W b hb (1550124/100000) := by
  let ν := coord hp h3 W b hb
  let lam := blockLaw ν
  let μ := FiniteLaw.uniform (ZMod p)
  intro x
  let f := cen lam (Restrict.dewL lam x)
  let g := cen lam (Restrict.dewR lam x)
  let u := observed ν f g
  let v := armTest ν f g
  have tests := actual_form h3 ν (f:=f) (g:=g) (FiveType.expect_cen ..) (FiveType.expect_cen ..)
  change Sector.qMat (jointZ DE D) (jointA DE D J) (paleyJ h3) (starFeat ν densityCap J x)=
      Eig.zqForm μ (paley p) skewMatrix u+2*μ.expect (fun t=>armPair (u t) (v t)) at tests
  have avg := μ.expect_mono (f:=fun t=> -K*(u t ⬝ᵥ u t+armEnergy (v t)))
    (g:=fun t=> -C*(u t ⬝ᵥ (potential *ᵥ u t))+2*C*armPair (u t) (v t)) (fun t=>by
      obtain ⟨a,d,q⟩ := observed_support hp h3 W b hb f g t
      exact lower_pointwise validated a d (u t) q (v t))
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul] at avg
  have phaseBound := mul_le_mul_of_nonneg_left (paley_phase h3 u) (show 0≤C by norm_num [C,kap])
  have norm := mul_le_mul_of_nonneg_left (frame x) (show 0≤K by norm_num [K,k])
  change K*μ.expect (fun t=>u t ⬝ᵥ u t+armEnergy (v t))≤K*‖x‖^2 at norm
  rw [show (1550124/100000:ℝ)=K by norm_num [K,k]]
  nth_rw 1 [show densityCap=C by norm_num [densityCap,C,kap]]
  change -K*‖x‖^2≤C*Sector.qMat (jointZ DE D) (jointA DE D J) (paleyJ h3) (starFeat ν densityCap J x)
  rw [tests]
  linarith only [avg,phaseBound,norm]

theorem selected_of_frame_above (validated : ∀a b x,0≤Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD.form (gate a b) x) (k : Fin 310) (lo : (bandOf k).1≤p) (hp : 10^24≤p)
    (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (frame : ∀ b : Y p,∀ hb : Function.Injective (unc b),FrameBound ((RowFoldE.band_prices k).1.trans lo) h3 W b hb) :
    MiddleRange.JointEstimate p (LayerCycles.E n) (F n) ((entry k).prices false .L) :=
  selected_of_features_above k lo hp h3 W n fun b hb=>features_of_frame validated _ h3 W b hb (frame b hb)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
