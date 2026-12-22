module

public import Supplement.SelectedUpperRowReservedEdges

/-! Identify the actual conditional row law with a uniform injection of
three coordinates avoiding the middle labels, and its folded kernel with
the six-edge kernel divided by its exact mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedEdge
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.Labellings Sarkozy.TailCorr Sarkozy.BlockRows Sarkozy.BlockInputs Sarkozy.UpperRecords

variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev E (n : TailNonempty p) := rowLaw1 (tailFieldLaws p n) .E rfl .E
noncomputable abbrev F (n : TailNonempty p) := rowLaw1 (tailFieldLaws p n) .F rfl .E
abbrev T (M : Finset (ZMod p)) := ExtractionK.pinLab M (fun (_ : Fin 3) (_ : ZMod p)=>(0:ℤ))

private theorem weightE (n : TailNonempty p) (a : Fin 3→X p) :
    (E n).weight a=if JInj a then 1/((injLabellings (ZMod p) (fieldGraph .E .E (Fin 1))).card:ℝ) else 0 := by
  change ((lam1 (tailFieldLaws p n) .E .E).map (fun y=>(rows0 y : Fin 3→X p))).weight a=_
  rw [one0E_eq]
  exact edgeless_rows_weight _ (fieldGraph_EE_noEdge _) (n.one .E .E) (Equiv.refl _) (cOne .E) a

open Classical in
private theorem weightF (n : TailNonempty p) (x b y : X p) :
    (F n).weight ![x,b,y]=if JInj ![x,b,y] ∧ edgesOK (chart p x) (chart p y) then
      1/((injLabellings (ZMod p) G).card:ℝ) else 0 := by
  change ((lam1 (tailFieldLaws p n) .F .E).map (fun z=>(rows0 z : Fin 3→X p))).weight ![x,b,y]=_
  rw [one0F_eq,graph_row_weight]
  change (if _∈injLabellings (ZMod p) G then _ else _)=_
  split
  next h => exact (ite_eq_left ((full_mem x b y).mp h)).symm
  next h => exact (ite_eq_right (fun e=>h ((full_mem x b y).mpr e))).symm

private theorem chart_mem (b : X p) (hb : Function.Injective b) (x : X p) :
    JInj ![x,b] ↔ chart p x∈T (univ.image b) := by
  classical
  simp only [inj2_iff,hb,true_and,T,ExtractionK.pinLab,ExtractionK.pinAllowed,mem_filter,mem_univ,
    ne_eq,not_true_eq_false,false_implies,forall_const,and_true]
  constructor
  · rintro ⟨h,avoid⟩
    exact ⟨fun i j he=>congrArg Prod.fst (h he),fun i=>avoid (i,())⟩
  · rintro ⟨h,avoid⟩
    exact ⟨fun ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ e=>Prod.ext (h i j e) rfl,fun ⟨i,⟨⟩⟩=>avoid i⟩

private theorem pinned_card (b : X p) (hb : Function.Injective b) : (T (univ.image b)).card=cntA (ZMod p) Q := by
  classical
  unfold cntA
  rw [←card_inj2 hb]
  exact card_equiv (chart p).symm fun z=>by
    simp only [mem_filter,mem_univ,true_and,chart_mem b hb,(chart p).apply_symm_apply]

noncomputable def pinnedLaw (n : TailNonempty p) (b : X p) : FiniteLaw (Y p) := (nubOf (E n) b).map (chart p)

theorem pinned_weight (hp : 9≤p) (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) (u : Y p) :
    (pinnedLaw n b).weight u = if u∈T (univ.image b) then 1/((T (univ.image b)).card:ℝ) else 0 := by
  classical
  have hbi := inj_of_nu (E n) (weightE n) hb
  have hc := cnt_pos (F:=ZMod p) (Q:=Q) (by rw [ZMod.card,show Fintype.card Q=3 by decide];omega)
  have hE : (0:ℝ)<(injLabellings (ZMod p) (fieldGraph .E .E (Fin 1))).card := by exact_mod_cast card_pos.mpr (n.one .E .E)
  unfold pinnedLaw
  rw [map_equiv_weight,nub_eq (E n) (weightE n) (one_div_pos.mpr hE) hc.1 hc.2 hbi,pinned_card b hbi]
  simp only [chart_mem b hbi,(chart p).apply_symm_apply,one_div]

theorem transfer (hp : 9≤p) (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) {r : ℝ}
    (H : FormBound (pinnedLaw n b) (foldCov (pinnedLaw n b) (fun x y=>raw x y /
      kf (pinnedLaw n b) raw (fun _=>1) (fun _=>1))) r) :
    FormBound (nubOf (E n) b) (foldCov (nubOf (E n) b) (foldUnit (E n) (F n) b)) r := by
  classical
  let ν := nubOf (E n) b
  let a : ℝ := 1/((T (univ.image b)).card:ℝ)
  let C : ℝ := 1/((injLabellings (ZMod p) G).card:ℝ)
  let B := (nuOf (E n)).weight b
  have Bpos : 0<B := lt_of_le_of_ne ((nuOf (E n)).nonneg b) (Ne.symm hb)
  have Cpos : 0<C := by
    have h : (0:ℝ)<(injLabellings (ZMod p) G).card := by exact_mod_cast card_pos.mpr (n.one .F .E)
    exact one_div_pos.mpr h
  have hbi := inj_of_nu (E n) (weightE n) hb
  have hc := cnt_pos (F:=ZMod p) (Q:=Q) (by rw [ZMod.card,show Fintype.card Q=3 by decide];omega)
  have hT := pinned_card b hbi
  have ap : 0<a := by dsimp only [a];rw [hT];apply one_div_pos.mpr;exact_mod_cast hc.2
  have hμ (x) : ν.weight x=(pinnedLaw n b).weight (chart p x) := by
    simp only [pinnedLaw,map_equiv_weight,Equiv.symm_apply_apply,ν]
  have support (x) (hx : ν.weight x≠0) : JInj ![x,b] ∧ ν.weight x=a := by
    rw [hμ,pinned_weight hp n b hb] at hx ⊢
    split at hx
    next hi => exact ⟨(chart_mem b hbi x).mpr hi,ite_eq_left hi⟩
    next => exact (hx rfl).elim
  apply folded_transfer (E n) (F n) b (chart p) (pinnedLaw n b) hμ raw (d:=C/(B*a*a)/64) (by positivity) _ H
  intro x y hx hy
  obtain ⟨jX,vX⟩ := support x hx
  obtain ⟨jY,vY⟩ := support y hy
  unfold kernelOf
  change (if B*ν.weight x*ν.weight y=0 then 0 else (F n).weight ![x,b,y]/(B*ν.weight x*ν.weight y))=_
  rw [vX,vY,ite_eq_right (mul_ne_zero (mul_ne_zero Bpos.ne' ap.ne') ap.ne'),weightF,raw_value]
  simp only [joint_disjoint x b y jX jY]
  split <;> ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedEdge
