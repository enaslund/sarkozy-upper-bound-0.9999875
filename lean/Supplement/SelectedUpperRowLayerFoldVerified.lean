module

public import Supplement.SelectedUpperRowLayerFoldComparison
public import Supplement.SelectedUpperRowOrderedMiddle
public import Supplement.FourCycleElementary

/-! The physical fold-covariance estimate for the reserved layer-field row,
at every prime in each of the 310 selected bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
open LayerCycles (X Y chart)
open ReservedFold (cov cov_map norm_left_map)
variable {p : ℕ} [Fact p.Prime]

def siteLabels (p : ℕ) : Y p ≃ Flat p where
  toFun := flatten
  invFun x t j := x (order (t,j))
  left_inv y := by funext t j; simp [flatten]
  right_inv x := by funext i; change x (order (order.symm i))=x i; rw [order.apply_symm_apply]

def read (p : ℕ) : X p ≃ Flat p := (chart p).trans (siteLabels p)

noncomputable def pair (P : FiniteLaw (Fin 3→X p)) (b : X p) :=
  (condLaw P b).map ((read p).prodCongr (read p))

private theorem flat (P : FiniteLaw (Fin 3→X p)) (b : X p) (hb : (nuOf P).weight b≠0)
    (s : Exterior.Sign) (T : Y p→Y p→Prop) [DecidableRel T] {c : ℝ} (hc : 0<c)
    (wt : ∀ x y,P.weight ![x,b,y]=if T (chart p x) (chart p y) then c else 0)
    (eq : ∀ x y,T x y ↔ Pair (chart p b) s (flatten x) (flatten y)) :
    FlatPair (pair P b) (chart p b) s := by
  classical
  refine ⟨c/(nuOf P).weight b,div_pos hc (lt_of_le_of_ne ((nuOf P).nonneg _) hb.symm),?_⟩
  intro u v
  rw [pair,map_equiv_weight]
  change (condLaw P b).weight ((read p).symm u,(read p).symm v)=_
  rw [condLaw_weight _ hb,wt]
  have e (z : Flat p) : flatten (chart p ((read p).symm z))=z := (read p).apply_symm_apply z
  have h := eq (chart p ((read p).symm u)) (chart p ((read p).symm v))
  rw [e,e] at h
  by_cases H : Pair (chart p b) s u v
  · rw [ite_eq_left H,ite_eq_left (h.mpr H)]
  · rw [ite_eq_right H,ite_eq_right (fun t=>H (h.mp t)),zero_div]

theorem physical_pair (h3 : p%4=3) (n : TailNonempty p) (b : X p)
    (he : (nuOf (LayerCycles.E n)).weight b≠0) (hf : (nuOf (F n)).weight b≠0) :
    FlatPair (pair (LayerCycles.E n) b) (chart p b) matchSign ∧
    FlatPair (pair (F n) b) (chart p b) sign := by
  classical
  let E := LayerCycles.E n
  let D := F n
  have inj := LayerCycles.middle_inj n b he
  have pe : FlatPair (pair E b) (chart p b) matchSign := flat E b he matchSign (LayerCycles.Admissible (chart p b))
    (one_div_pos.mpr (show (0:ℝ)<(injLabellings (ZMod p) LayerCycles.G).card by exact_mod_cast (n.one .E .L).card_pos))
    (fun x y=>LayerCycles.row_weight n x b y) (matching_pair h3 (chart p b) · · inj)
  have pf : FlatPair (pair D b) (chart p b) sign := flat D b hf sign (Admissible (chart p b))
    (one_div_pos.mpr (show (0:ℝ)<(injLabellings (ZMod p) G).card by exact_mod_cast (n.one .F .L).card_pos))
    (fun x y=>row_weight n x b y) (fold_pair (chart p b) · · inj)
  exact ⟨pe,pf⟩

theorem physical (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (he : (nuOf (LayerCycles.E n)).weight b≠0) :
    FormBound (nubOf (LayerCycles.E n) b)
      (foldCov (nubOf (LayerCycles.E n) b) (foldUnit (LayerCycles.E n) (F n) b)) ((167/10)*(√(p:ℝ))⁻¹) := by
  classical
  let E := LayerCycles.E n
  let D := F n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans hp
  have hyp := (tail_upperDatumHyp p W h20 n).one0 .L
  have supp : GamSupported E D := hyp.supp
  have hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,E.weight (ω ∘ σ)=E.weight ω := hyp.exch
  have pos := (OrderedMiddle.reserved hp W n (le_refl _) b he).1
  rw [midDens_eq_ratio _ _ supp he] at pos
  have hf : (nuOf D).weight b≠0 := fun u=>by rw [u,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
  have inj := LayerCycles.middle_inj n b he
  have supports : FlatPair (pair E b) (chart p b) matchSign ∧ FlatPair (pair D b) (chart p b) sign := physical_pair h3 n b he hf
  obtain ⟨pe,pf⟩ := supports
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  intro f g
  have H := pair_form hp h3 W (chart p b) inj four _ _ pe pf (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.fold_cov_eq _ _ supp he hf]
  simpa only [pair,cov_map,norm_left_map _ _ hex he] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀ k : Fin 310,(167/10:ℚ) ≤ ((entry k).prices false .L).cF := by decide +kernel

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (hb : (nuOf (LayerCycles.E n)).weight b≠0) :
    FormBound (nubOf (LayerCycles.E n) b) (foldCov (nubOf (LayerCycles.E n) b) (foldUnit (LayerCycles.E n) (F n) b))
      ((((entry k).prices false .L).cF:ℝ)*(√(p:ℝ))⁻¹) := by
  apply FormBound.mono (physical ((RowFoldE.band_prices k).1.trans lo) h3 W n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := (Rat.cast_le (K:=ℝ)).mpr (prices k)
  push_cast at h
  exact h

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
