module

public import Supplement.SelectedMiddleL20TiltCoreFibre

/-! Rotating the three pairs in an accepting six-vertex rectangle gives an
exact four-sign count for each pinned ordered core pair, including its zeros. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering
open Sarkozy.Variance.WeightedMoment Sarkozy.SpectralC.TwoLabel
variable {p : ℕ} [Fact p.Prime]

def quad (a b : ZMod p×ZMod p) := ![a.1,a.2,b.1,b.2]

def arrows (a b : ZMod p×ZMod p) : Prop :=
  chi (b.1-a.1)=1 ∧ chi (b.2-a.1)=1 ∧ chi (b.1-a.2)=1 ∧ chi (b.2-a.2)=1

def receives (a : ZMod p×ZMod p) (C : Fin 4→ZMod p) := Accepts a.1 C ∧ Accepts a.2 C

noncomputable instance (a : ZMod p×ZMod p) (C : Fin 4→ZMod p) : Decidable (receives a C) := Classical.propDecidable _

theorem adm_iff (a b : ZMod p×ZMod p) : Adm (quad a b) ↔ a.1≠a.2 ∧ b.1≠b.2 ∧ arrows a b := by
  rw [adm_iff_isAdm]
  change IsAdm p a.1 a.2 b.1 b.2 ↔ _
  simp only [IsAdm,arrows,chi_eq_one_iff]

theorem receives_iff (h3 : p%4=3) (a b c : ZMod p×ZMod p) :
    receives c (quad a b) ↔ arrows c a ∧ arrows b c := by
  have neg (u v : ZMod p) : chi (u-v)= -1 ↔ chi (v-u)=1 := by
    rw [chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) u v]; constructor <;> intro h <;> linarith
  change ( (chi (c.1-a.1)= -1 ∧ chi (c.1-a.2)= -1 ∧ chi (c.1-b.1)=1 ∧ chi (c.1-b.2)=1) ∧
    (chi (c.2-a.1)= -1 ∧ chi (c.2-a.2)= -1 ∧ chi (c.2-b.1)=1 ∧ chi (c.2-b.2)=1)) ↔ _
  simp only [neg,arrows]
  tauto

def fill (side : Bool) (a s : ZMod p×ZMod p) := if side then quad s a else quad a s

theorem cycle (h3 : p%4=3) (side : Bool) (a b : PairT (ZMod p)) (s : ZMod p×ZMod p) :
    (Adm (fill side a.val s) ∧ receives b.val (fill side a.val s)) ↔
    (Adm (marks side a.val b.val) ∧ s.1≠s.2 ∧ receives s (marks side a.val b.val)) := by
  have A := a.property
  have B := b.property
  cases side
  · change (Adm (quad a.val s) ∧ receives b.val (quad a.val s)) ↔
      (Adm (quad b.val a.val) ∧ s.1≠s.2 ∧ receives s (quad b.val a.val))
    rw [adm_iff,adm_iff,receives_iff h3,receives_iff h3]; tauto
  · change (Adm (quad s a.val) ∧ receives b.val (quad s a.val)) ↔
      (Adm (quad a.val b.val) ∧ s.1≠s.2 ∧ receives s (quad a.val b.val))
    rw [adm_iff,adm_iff,receives_iff h3,receives_iff h3]; tauto

noncomputable def entry (b : PairT (ZMod p)) (C : Fin 4→ZMod p) : ℝ :=
  if h : Adm C then Rk ⟨C,h⟩ b else 0

theorem entry_bool (h3 : p%4=3) (b : PairT (ZMod p)) (C : Fin 4→ZMod p) :
    entry b C = if Adm C ∧ receives b.val C then 256 else 0 := by
  classical
  by_cases hC : Adm C
  · have hm := JointRows.PaleyGauss.chi_neg_one h3
    rw [entry,dite_eq_left hC]
    unfold Rk receives
    rcases Kz_dichotomy hm hC b.val.1 with h|h <;> rcases Kz_dichotomy hm hC b.val.2 with e|e <;>
      norm_num [hC,h.1,h.2,e.1,e.2]
  · simp [entry,hC]

theorem filled_entry (h3 : p%4=3) (side : Bool) (a b : PairT (ZMod p)) (s : ZMod p×ZMod p) :
    entry b (fill side a.val s)=if Adm (marks side a.val b.val) then
      (if s.1=s.2 then 0 else Kz s.1 (marks side a.val b.val)*Kz s.2 (marks side a.val b.val)) else 0 := by
  classical
  rw [entry_bool h3]
  simp only [cycle h3]
  by_cases h : Adm (marks side a.val b.val)
  · rw [ite_eq_left h]
    by_cases e : s.1=s.2
    · simp [e]
    · rw [ite_eq_right e]
      rcases Kz_dichotomy (JointRows.PaleyGauss.chi_neg_one h3) h s.1 with h1|h1 <;>
        rcases Kz_dichotomy (JointRows.PaleyGauss.chi_neg_one h3) h s.2 with h2|h2 <;>
        norm_num [receives,h,e,h1.1,h1.2,h2.1,h2.2]
  · simp [h]

theorem sum_pinned (side : Bool) (a : ZMod p×ZMod p) (F : (Fin 4→ZMod p)→ℝ) :
    (∑ C, if pairAt side C=a then F C else 0)=∑ u,∑ v,F (fill side a (u,v)) := by
  rw [←(fourEquiv (p:=p)).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rcases a with ⟨s,t⟩
  cases side
  · change (∑ i : ZMod p, ∑ j : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
      if (i,j)=(s,t) then F (quad (i,j) (u,v)) else 0)=_
    simp [Prod.mk.injEq,ite_and,Finset.sum_ite_irrel,fill]
  · change (∑ u : ZMod p, ∑ v : ZMod p, ∑ i : ZMod p, ∑ j : ZMod p,
      if (i,j)=(s,t) then F (quad (u,v) (i,j)) else 0)=_
    simp [Prod.mk.injEq,ite_and,fill]

theorem sum_distinct (f : ZMod p→ℝ) :
    (∑ u, ∑ v, if u=v then 0 else f u*f v) = (∑ z,f z)^2 - ∑ z,f z^2 := by
  have e (u v : ZMod p) : (if u=v then 0 else f u*f v)=f u*f v-(if v=u then f u^2 else 0) := by
    by_cases h : u=v <;> simp [h,Ne.symm,pow_two]
  simp only [e,sum_sub_distrib,←mul_sum,←sum_mul,sum_ite_eq',mem_univ,ite_true,pow_two]

variable [Nonempty (CoreT (ZMod p))]

theorem pin_eq (h3 : p%4=3) (side : Bool) (a b : PairT (ZMod p)) :
    coreLaw.expect (fun C => if corePair side C=a then Rk C b else 0)=
    (if Adm (marks side a.val b.val) then
      (p:ℝ)^2*Kbar (marks side a.val b.val)^2-16*(p:ℝ)*Kbar (marks side a.val b.val) else 0)/
      Fintype.card (CoreT (ZMod p)) := by
  classical
  let F (C : Fin 4→ZMod p) := if pairAt side C=a.val then entry b C else 0
  have ad (C : CoreT (ZMod p)) : (if corePair side C=a then Rk C b else 0)=F C.val := by
    have e : corePair side C=a ↔ pairAt side C.val=a.val := Subtype.ext_iff.trans (by rw [corePair_val])
    simp only [F,entry,C.property,dite_eq_left,e]
  rw [coreLaw,FiniteLaw.expect_uniform]; simp only [ad]; congr 1
  have off (C : Fin 4→ZMod p) (h : ¬Adm C) : F C=0 := by simp [F,entry,h]
  rw [←sum_subtype (univ.filter (fun C : Fin 4→ZMod p => Adm C)) (by simp) F,sum_filter]
  have e (C : Fin 4→ZMod p) : (if Adm C then F C else 0)=F C := by by_cases h : Adm C <;> simp [h,off]
  simp only [e,F,sum_pinned,filled_entry h3]
  let V := marks side a.val b.val
  by_cases h : Adm V
  · have D (z : ZMod p) : Kz z V^2=16*Kz z V := by
      rcases Kz_dichotomy (JointRows.PaleyGauss.chi_neg_one h3) h z with e|e <;> rw [e.2] <;> norm_num
    change (∑ u,∑ v,if Adm V then (if u=v then 0 else Kz u V*Kz v V) else 0)=if Adm V then _ else _
    simp only [h,ite_true,sum_distinct,D,←mul_sum]
    unfold Kbar
    rw [ZMod.card]
    have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    field_simp; ring
  · change (∑ u,∑ v,(if Adm V then _ else (0:ℝ)))=if Adm V then _ else _
    simp [h]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
