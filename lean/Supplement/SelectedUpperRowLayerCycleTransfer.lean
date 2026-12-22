module

public import Supplement.SelectedUpperRowLayerCycles

/-! Transfer an estimate for the uniform pinned rotation cycles to the
physical matching covariance on the reserved EF row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV
open Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.UpperRecords Sarkozy.Labellings Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

private theorem exchange (n : TailNonempty p) (σ : Equiv.Perm (Fin 3)) (ω : Fin 3→X p) :
    (E n).weight (ω ∘ σ)=(E n).weight ω := by
  have inv : GraphInv (tailFieldLaws p n).one := fun a b π h f=>
    graphLaw_expect_comp (fieldGraph a b (Fin 1)) (n.one a b) π h f
  exact rows0_weight_comp _ σ (lamOf_inv (tailFieldLaws p n).one inv (fun _ : Unit=>(0:Fin 1)) .E .L
    σ (Equiv.refl _) (typeE_preserves σ) (preserves_refl _)) ω

private theorem pull_corr {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (e : X≃Y)
    (P : FiniteLaw (X×X)) {r : ℝ}
    (h : CorrLe (P.map (e.prodCongr e)) Prod.fst Prod.snd r) : CorrLe P Prod.fst Prod.snd r := by
  intro f g hf hg
  let F := fun y=>f (e.symm y)
  let G := fun y=>g (e.symm y)
  have expect (k : Y×Y→ℝ) : (P.map (e.prodCongr e)).expect k=P.expect (fun z=>k (e z.1,e z.2)) :=
    FiniteLaw.expect_map .. 
  have a : (P.map (e.prodCongr e)).expect (fun z=>F z.1)=0 := by simpa only [expect,F,e.symm_apply_apply] using hf
  have b : (P.map (e.prodCongr e)).expect (fun z=>G z.2)=0 := by simpa only [expect,G,e.symm_apply_apply] using hg
  simpa only [expect,F,G,e.symm_apply_apply] using h F G a b

open Classical in
theorem matching_of_corr (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) {r : ℝ} (hr : 0≤r)
    (H : ∀ (t : Y p),Function.Injective (fun v : Fin 2×Fin 3=> t v.1 v.2) → ∀ (μ : FiniteLaw (Y p×Y p)) (c : ℝ),
      (∀ z,μ.weight z=if Admissible t z.1 z.2 then c else 0) → CorrLe μ Prod.fst Prod.snd r) :
    FormBound (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b)) r := by
  let e := chart p
  let P := condLaw (E n) b
  let ν := P.map (e.prodCongr e)
  have weight (z : Y p×Y p) : ν.weight z=if Admissible (e b) z.1 z.2 then
      (1/((injLabellings (ZMod p) G).card:ℝ))/(nuOf (E n)).weight b else 0 := by
    obtain ⟨x,y⟩ := z
    unfold ν
    rw [map_equiv_weight]
    change (condLaw (E n) b).weight (e.symm x,e.symm y)=_
    rw [condLaw_weight _ hb,row_weight]
    change (if Admissible (e b) (e (e.symm x)) (e (e.symm y)) then _ else 0)/_=_
    rw [e.apply_symm_apply,e.apply_symm_apply]
    split <;> first | rfl | exact zero_div _
  have h := pull_corr e P (H (e b) (middle_inj n b hb) ν _ weight)
  intro f g
  unfold matchCov
  rw [kf_sub_one,kf_kernelOf_eq (E n) (E n) (gamSupported_self _ (exchange n (Equiv.swap 0 2))) hb rfl]
  exact exact_rows _ P (condLaw_exact _ (exchange n) hb) (maxCorr_le_of_corrLe hr h) hr f g

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
