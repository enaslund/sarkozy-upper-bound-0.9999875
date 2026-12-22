module

public import Supplement.SelectedUpperRowLayerJointFrame
public import Supplement.SelectedUpperRowLayerJointFrameEnergy

/-! The large-prime reserved-L joint row follows from off-diagonal
two-character covariance on the single-site pinned cells. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Matrix Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
open LayerCycles (Y)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem frame_energy_identity (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) :
    let μ := FiniteLaw.uniform (ZMod p)
    let u := observed ν f g
    let v := armTest ν f g
    μ.expect (fun t=>u t ⬝ᵥ u t+armEnergy (v t)) =
    (∑i,ip μ (featU ν densityCap f i) (featU ν densityCap f i))+
    (∑s : J,ip μ (armCoordinate ν f s) (armCoordinate ν f s))+
    ((∑i,ip μ (featU ν densityCap g i) (featU ν densityCap g i))+
    (∑s : J,ip μ (armCoordinate ν g s) (armCoordinate ν g s))) := by
  classical
  intro μ u v
  have arm (c : Arms) (t : ZMod p) : v t c/weight c =
    Sum.elim (fun s : J=>armCoordinate ν f s t) (fun s : J=>armCoordinate ν g s t) c := by
    have membership : t∈cellUnion ν ↔ ∃i,(ν i).weight t≠0 := by
      simp only [cellUnion,mem_filter,mem_univ,true_and]
    by_cases h : ∃i,(ν i).weight t≠0
    · have hm := membership.mpr h
      cases c <;> simp only [v,armTest,ite_eq_left h,armCoordinate,ite_eq_left hm,weight,armSet,Sum.elim_inl,Sum.elim_inr] <;> ring
    · have hm := fun hmem=>h (membership.mp hmem)
      cases c <;> simp only [v,armTest,ite_eq_right h,armCoordinate,ite_eq_right hm,zero_div,Sum.elim_inl,Sum.elim_inr]
  simp only [FiniteLaw.expect_add,dotProduct,armEnergy,expect_finset_sum,arm,pow_two]
  rw [←index.sum_comp]
  simp only [Fintype.sum_sum_type,u,observed,Equiv.symm_apply_apply,sing,Sum.elim_inl,Sum.elim_inr,ip]
  ring

theorem frame_of_covariance (hp : 10^14≤p) (hi : 10^24≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (b : Y p) (hb : Function.Injective (unc b)) (hc : CovarianceBound (coord hp h3 W b hb) (30*(√(p:ℝ))⁻¹)) :
    FrameBound hp h3 W b hb := by
  let ν := coord hp h3 W b hb
  let lam := blockLaw ν
  have ds := pinned_density hp ((by norm_num : 120000000000000≤10^24).trans hi) h3 W b hb
  intro x
  let f := cen lam (Restrict.dewL lam x)
  let g := cen lam (Restrict.dewR lam x)
  change (FiniteLaw.uniform (ZMod p)).expect (fun t=>observed ν f g t ⬝ᵥ observed ν f g t+armEnergy (armTest ν f g t))≤_
  rw [frame_energy_identity ν f g]
  have left := energy_one hi ν ds hc f (FiveType.expect_cen ..)
  have right := energy_one hi ν ds hc g (FiveType.expect_cen ..)
  apply (add_le_add left right).trans
  have norm := ip_dew_le lam x
  rw [ip_self_eq,ip_self_eq] at norm ⊢
  have a := pow_le_pow_left₀ (FiveType.nrm_nonneg lam f) (RowsA.nrm_cen_le lam (Restrict.dewL lam x)) 2
  have d := pow_le_pow_left₀ (FiveType.nrm_nonneg lam g) (RowsA.nrm_cen_le lam (Restrict.dewR lam x)) 2
  exact (add_le_add a d).trans norm

theorem selected_of_covariance_above (validated : ∀a b x,0≤Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD.form (gate a b) x) (k : Fin 310) (lo : (bandOf k).1≤p) (hp : 10^24≤p)
    (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (hc : ∀ b : Y p,∀ hb : Function.Injective (unc b),
      CovarianceBound (coord ((RowFoldE.band_prices k).1.trans lo) h3 W b hb) (30*(√(p:ℝ))⁻¹)) :
    MiddleRange.JointEstimate p (LayerCycles.E n) (F n) ((entry k).prices false .L) :=
  selected_of_frame_above validated k lo hp h3 W n fun b hb=>frame_of_covariance _ hp h3 W b hb (hc b hb)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
