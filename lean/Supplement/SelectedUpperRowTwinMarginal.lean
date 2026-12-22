module

public import Supplement.SelectedUpperRowTwinNormalized

/-! The physical ordinary two-layer fold marginal estimate at every price in the 310 selected bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
open Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.UpperRecords Sarkozy.JointRows Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.BlockInputs
variable {p : ℕ} [Fact p.Prime]

theorem physical (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (he : (nuOf (Twin.E n)).weight b≠0) :
    nrm (nubOf (Twin.E n) b) (fun x=>kone (nubOf (Twin.E n) b)
      (foldUnit (Twin.E n) (F n) b) x-1)≤61*(√(p:ℝ))⁻¹ := by
  let E := Twin.E n
  let D := F n
  let μ := nubOf E b
  let K := foldUnit E D b
  let g := fun x=>kone μ K x-1
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans hp
  have hyp := (tail_upperDatumHyp p W h20 n).two0 .F
  have supp : GamSupported E D := hyp.supp
  have hex : ∀σ : Equiv.Perm (Fin 3),∀ ω,E.weight (ω ∘ σ)=E.weight ω := hyp.exch
  have pos := (OrderedMiddle.ordinary .F (by decide) hp W n (le_refl _) b he).1
  rw [midDens_eq_ratio _ _ supp he] at pos
  have hf : (nuOf D).weight b≠0 := fun u=>by rw [u,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
  have inj := middle_inj n b he
  have pe : FlatPair (pair E b) (read p b) matchSign := physical_pair n false b inj he
  have pf : FlatPair (pair D b) (read p b) sign := physical_pair n true b inj hf
  have H := form hp h3 W inj _ _ pe pf (g ∘ (read p).symm)
  unfold pair at H
  rw [ReservedFold.norm_left_map (read p) E hex he g] at H
  simp only [FiniteLaw.expect_map,Equiv.prodCongr_apply,
    Function.comp_def,Prod.map,Equiv.symm_apply_apply] at H
  change |(condLaw D b).expect (fun z=>g z.1)-(condLaw E b).expect (fun z=>g z.1)|≤
    (61*(√(p:ℝ))⁻¹)*nrm μ g at H
  have eq : nrm μ g^2=(condLaw D b).expect (fun z=>g z.1)-(condLaw E b).expect (fun z=>g z.1) := by
    have m := ReservedFold.fold_unit_expect E D supp he hf g (fun _=>1)
    have e := (condLaw_exact E hex he).1 g
    simp only [mul_one] at m
    simp only [one_mul] at e
    rw [←ip_self_eq,←m,e,kf_one_right]
    unfold ip
    rw [←FiniteLaw.expect_sub]
    exact μ.expect_congr fun x=>by change g x*(kone μ K x-1)=g x*kone μ K x-g x;ring
  rw [←eq,abs_of_nonneg (sq_nonneg _)] at H
  change nrm μ g≤_
  by_cases zero : nrm μ g=0
  · rw [zero];positivity
  · have pos : 0<nrm μ g := lt_of_le_of_ne (FiveType.nrm_nonneg _ _) (Ne.symm zero)
    exact (mul_le_mul_iff_left₀ pos).mp (by simpa only [pow_two] using H)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀ k : Fin 310,(61:ℚ) ≤ ((entry k).prices true .F).marginal := by decide +kernel

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (hb : (nuOf (Twin.E n)).weight b≠0) :
    nrm (nubOf (Twin.E n) b) (fun x=>kone (nubOf (Twin.E n) b)
      (foldUnit (Twin.E n) (F n) b) x-1) ≤ ((((entry k).prices true .F).marginal:ℝ)*(√(p:ℝ))⁻¹) := by
  apply (physical ((RowFoldE.band_prices k).1.trans lo) h3 W n b hb).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := (Rat.cast_le (K:=ℝ)).mpr (prices k)
  push_cast at h
  exact h

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
