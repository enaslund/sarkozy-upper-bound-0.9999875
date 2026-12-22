module

public import Supplement.SelectedOrdinaryBaseChart

/-! Recovery of the two honest conditional pair laws and their covariance
forms. Both functions are measured in the matching conditional marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows
  Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
open ReservedFold (cov cov_map norm_left_map)
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev physicalPrice (d : Bool) : ℝ := if d then 183 else 173/2
theorem pair_form (lo : chartFloor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (d : Bool) (h4 : Sarkozy.Extraction.FourCycleBound p) (tbl : Replayed d) (D : Centered (law (small_of_chart lo) W hb) d)
    (M P : FiniteLaw (Flat p×Flat p)) (hM : FlatPair M b matchSign) (hP : FlatPair P b (matrix d)) (f g : Flat p→ℝ) :
    |cov P f g|≤(physicalPrice d*(√(p:ℝ))⁻¹)*nrm (Thin.left M) f*nrm (Thin.left M) g := by
  let hp := small_of_chart lo
  let μ := law hp W hb
  let K := OrdinaryLayer.Joint.sk p d
  let r := (√(p:ℝ))⁻¹
  have err := cov_error lo h3 W hb h4 d tbl D P hP f g
  let a := kf μ K (cen μ f) (cen μ g)
  have sep : |cov P f g|≤|cov P f g-a|+|a| := by simpa only [sub_add_cancel] using abs_add_le (cov P f g-a) a
  have st := strict_star hp h3 W hb d (OrdinaryLayer.scalar h3 d) (cen μ f) (cen μ g) (expect_cen ..) (expect_cen ..)
  have hr : 0≤r := by positivity
  have s0 : 0≤ strictPrice d*r := by cases d <;> norm_num only [strictPrice,Bool.false_eq_true,ite_false,ite_true] <;> positivity
  have total : |cov P f g|≤(strictPrice d+chartPrice d)*r*nrm μ f*nrm μ g := by
    have B := mul_le_mul (mul_le_mul_of_nonneg_left (RowsA.nrm_cen_le μ f) s0) (RowsA.nrm_cen_le μ g)
      (FiveType.nrm_nonneg _ _) (mul_nonneg s0 (FiveType.nrm_nonneg _ _))
    have H := sep.trans (add_le_add err (st.trans B))
    linarith only [H]
  have c0 : 0≤(strictPrice d+chartPrice d)*r := by cases d <;> norm_num only [strictPrice,chartPrice,Bool.false_eq_true,ite_false,ite_true] <;> positivity
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (matching_norm_tight hp W hb M hM f) c0) (matching_norm_tight hp W hb M hM g)
    (FiveType.nrm_nonneg _ _) (mul_nonneg c0 (mul_nonneg (by norm_num) (FiveType.nrm_nonneg _ _)))
  apply (total.trans h).trans
  have nn := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (Thin.left M) f) (FiveType.nrm_nonneg (Thin.left M) g))
  cases d <;> norm_num only [strictPrice,chartPrice,physicalPrice,Bool.false_eq_true,ite_false,ite_true] <;> linarith only [nn]

theorem physical_fold (lo : chartFloor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (tbl : Replayed true)
    (mom : ∀b: Flat p,∀hb : Function.Injective b,Centered (law (small_of_chart lo) W hb) true)
    (n : TailNonempty p) (b : X p) (he : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (foldCov (nubOf (E n) b) (foldUnit (E n) (F n) b)) (183*(√(p:ℝ))⁻¹) := by
  let M := E n
  let D := F n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans (small_of_chart lo)
  have hyp := (tail_upperDatumHyp p W h20 n).two0 .L
  have supp : GamSupported M D := hyp.supp
  have hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,M.weight (ω ∘ σ)=M.weight ω := hyp.exch
  have pos := (OrderedMiddle.ordinary .L (by decide) (small_of_chart lo) W n (le_refl _) b he).1
  rw [midDens_eq_ratio _ _ supp he] at pos
  have hf : (nuOf D).weight b≠0 := fun u=>by rw [u,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
  have inj := middle_inj n b he
  have pe : FlatPair (pair M b) (read p b) matchSign := physical_pair n false b inj he
  have pf : FlatPair (pair D b) (read p b) sign := physical_pair n true b inj hf
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  intro f g
  have H := pair_form lo h3 W inj true four tbl (mom _ inj) _ _ pe pf (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.fold_cov_eq _ _ supp he hf]
  norm_num only [physicalPrice,ite_true] at H
  simpa only [pair,cov_map,norm_left_map _ _ hex he] using H

theorem physical_match (lo : chartFloor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (tbl : Replayed false)
    (mom : ∀b: Flat p,∀hb : Function.Injective b,Centered (law (small_of_chart lo) W hb) false)
    (n : TailNonempty p) (b : X p) (he : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b)) ((173/2)*(√(p:ℝ))⁻¹) := by
  let M := E n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans (small_of_chart lo)
  have hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,M.weight (ω ∘ σ)=M.weight ω := ((tail_upperDatumHyp p W h20 n).two0 .L).exch
  have inj := middle_inj n b he
  have pe : FlatPair (pair M b) (read p b) matchSign := physical_pair n false b inj he
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  intro f g
  have H := pair_form lo h3 W inj false four tbl (mom _ inj) _ _ pe pe (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.match_cov_eq _ hex he]
  norm_num only [physicalPrice,Bool.false_eq_true,ite_false] at H
  simpa only [pair,cov_map,norm_left_map _ _ hex he] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀k : Fin 310, (173/2:ℚ) ≤ min ((entry k).prices true .L).cE (bandOrd k .L).h ∧
    (183:ℚ)≤((entry k).prices true .L).cF := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
