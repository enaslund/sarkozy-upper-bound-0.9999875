module

public import Supplement.SelectedReservedLowMasks
public import Supplement.SelectedReservedLowFrameEnergy

/-! The weighted Schur form is tested only where its own rows can be observed. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
open Finset Matrix Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
open Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
open LayerCycles (Y)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem frame_identity (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) :
    let μ := FiniteLaw.uniform (ZMod p)
    let u := observed ν f g
    let v := masked ν f g
    μ.expect (fun t=>u t ⬝ᵥ u t+armEnergy (v t)) =
    (∑i,ip μ (featU ν densityCap f i) (featU ν densityCap f i))+
    (∑s : J,ip μ (armCoordinate ν (fun z=>region ν false z) f s) (armCoordinate ν (fun z=>region ν false z) f s))+
    ((∑i,ip μ (featU ν densityCap g i) (featU ν densityCap g i))+
    (∑s : J,ip μ (armCoordinate ν (fun z=>region ν true z) g s) (armCoordinate ν (fun z=>region ν true z) g s))) := by
  classical
  intro μ u v
  have arm (c : Arms) (t : ZMod p) : v t c/weight c =
    Sum.elim (fun s : J=>armCoordinate ν (fun z=>region ν false z) f s t)
      (fun s : J=>armCoordinate ν (fun z=>region ν true z) g s t) c := by
    by_cases h : t∈region ν (side c) (armSet c)
    · have inAll := region_subset ν _ _ h
      obtain ⟨i,hi⟩ := (mem_filter.mp inAll).2
      have some : ∃j,(ν j).weight t≠0 := ⟨i,hi⟩
      cases c <;> simp only [v,masked,armTest,ite_eq_left some,armCoordinate,side,armSet,weight,Sum.elim_inl,Sum.elim_inr] at * <;> simp only [ite_eq_left h] <;> ring
    · have vanish : v t c=0 := ite_eq_right h
      rw [vanish,zero_div]
      cases c <;> exact (ite_eq_right h).symm
  simp only [FiniteLaw.expect_add,dotProduct,armEnergy,expect_finset_sum,arm,pow_two]
  rw [←index.sum_comp]
  simp only [Fintype.sum_sum_type,u,observed,Equiv.symm_apply_apply,sing,Sum.elim_inl,Sum.elim_inr,ip]
  ring

def RawBound (ν : I→FiniteLaw (ZMod p)) : Prop :=
  ∀ d (s : J) (h : ZMod p→ℝ), (∀t,t∉region ν d s → h t=0) →
    ip (blockLaw ν) (wOp ν s h) (wOp ν s h) ≤ densityCap*(√(p:ℝ))⁻¹^2*setWeight s^2*ip (FiniteLaw.uniform (ZMod p)) h h

theorem features_of_raw (hp : 10^14≤p) (lo : 183618441838592≤p) (h3 : p%4=3)
    (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective (unc b))
    (raw : RawBound (coord hp h3 W b hb)) : FeatureLower hp h3 W b hb (14505/1000) := by
  let ν := coord hp h3 W b hb
  let lam := blockLaw ν
  let μ := FiniteLaw.uniform (ZMod p)
  have ds := pinned_density hp ((by decide : 120000000000000≤183618441838592).trans lo) h3 W b hb
  intro x
  let f := cen lam (Restrict.dewL lam x)
  let g := cen lam (Restrict.dewR lam x)
  let u := observed ν f g
  let v := masked ν f g
  have tests := actual_form h3 ν (f:=f) (g:=g) (FiveType.expect_cen ..) (FiveType.expect_cen ..)
  change Sector.qMat (jointZ DE D) (jointA DE D J) (paleyJ h3) (starFeat ν densityCap J x)=
      Eig.zqForm μ (paley p) skewMatrix u+2*μ.expect (fun t=>armPair (u t) (armTest ν f g t)) at tests
  have mask : μ.expect (fun t=>armPair (u t) (armTest ν f g t))=μ.expect (fun t=>armPair (u t) (v t)) :=
    μ.expect_congr fun t=>(paired ν f g t).symm
  rw [mask] at tests
  have avg := μ.expect_mono (f:=fun t=> -K*(u t ⬝ᵥ u t+armEnergy (v t)))
    (g:=fun t=> -C*(u t ⬝ᵥ (potential *ᵥ u t))+2*C*armPair (u t) (v t)) (fun t=>by
      obtain ⟨a,d,q⟩ := observed_support hp h3 W b hb f g t
      exact lower_pointwise validated a d (u t) q (v t))
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul] at avg
  have phase := mul_le_mul_of_nonneg_left (paley_phase h3 u) (show 0≤C by norm_num [C,kap])
  have en : μ.expect (fun t=>u t ⬝ᵥ u t+armEnergy (v t))≤‖x‖^2 := by
    change (FiniteLaw.uniform (ZMod p)).expect (fun t=>observed ν f g t ⬝ᵥ observed ν f g t+armEnergy (masked ν f g t))≤_
    rw [frame_identity ν f g]
    have lhs := energy_one ν ds (fun s=>region ν false s) (raw false) f (FiveType.expect_cen ..)
    have rhs := energy_one ν ds (fun s=>region ν true s) (raw true) g (FiveType.expect_cen ..)
    apply (add_le_add lhs rhs).trans
    have norms := ip_dew_le lam x
    rw [ip_self_eq,ip_self_eq] at norms ⊢
    have a := pow_le_pow_left₀ (FiveType.nrm_nonneg lam f) (RowsA.nrm_cen_le lam (Restrict.dewL lam x)) 2
    have d := pow_le_pow_left₀ (FiveType.nrm_nonneg lam g) (RowsA.nrm_cen_le lam (Restrict.dewR lam x)) 2
    exact (add_le_add a d).trans norms
  have norm := mul_le_mul_of_nonneg_left en (show 0≤K by norm_num [K,k])
  rw [show (14505/1000:ℝ)=K by norm_num [K,k]]
  nth_rw 1 [show densityCap=C by norm_num [densityCap,C,kap]]
  change -K*‖x‖^2≤C*Sector.qMat (jointZ DE D) (jointA DE D J) (paleyJ h3) (starFeat ν densityCap J x)
  rw [tests]
  linarith only [avg,phase,norm]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
