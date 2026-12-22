module

public import Supplement.SelectedMiddleL20Completions

/-! Parametrize the odd completions by two common successors of the old pair
and two vertices in the resulting four-way signed neighbourhood. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Odd
open Finset Sarkozy.L20Cap Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]
abbrev F (p : ℕ) := ZMod p

def successors (b : PairT (F p)) := univ.filter fun x =>
  quadraticChar (F p) (x-b.val.1)=1 ∧ quadraticChar (F p) (x-b.val.2)=1

def beta (b : PairT (F p)) (a : F p×F p) : Fin 4→F p := ![b.val.1,b.val.2,a.1,a.2]
def signs : Fin 4→ℤ := ![-1,-1,1,1]

def options (b : PairT (F p)) (a : F p×F p) :=
  admissible (beta b a) signs (univ.image (beta b a))

private theorem succ_ne {b : PairT (F p)} {a : F p} (ha : a∈successors b) :
    b.val.1≠a ∧ b.val.2≠a := by
  obtain ⟨h0,h1⟩ := (mem_filter.mp ha).2
  constructor <;> intro e
  · rw [e,sub_self,quadraticChar_zero] at h0; norm_num at h0
  · rw [e,sub_self,quadraticChar_zero] at h1; norm_num at h1

theorem beta_inj {b : PairT (F p)} {a : F p×F p} (ha : a∈(successors b).offDiag) :
    Function.Injective (beta b a) := by
  obtain ⟨h0,h1,hd⟩ := mem_offDiag.mp ha
  obtain ⟨s00,s10⟩ := succ_ne h0
  obtain ⟨s01,s11⟩ := succ_ne h1
  have hb := b.property
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [beta]

theorem opt {b : PairT (F p)} {a : F p×F p} {v : F p} : v∈options b a ↔
    quadraticChar (F p) (v-b.val.1)= -1 ∧ quadraticChar (F p) (v-b.val.2)= -1 ∧
    quadraticChar (F p) (v-a.1)=1 ∧ quadraticChar (F p) (v-a.2)=1 := by
  simp only [options,admissible,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨_,h⟩; exact ⟨h 0,h 1,h 2,h 3⟩
  · intro h
    have he (k : Fin 4) : quadraticChar (F p) (v-beta b a k)=signs k := by
      fin_cases k <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
    refine ⟨?_,he⟩
    rintro hv
    obtain ⟨k,_,hk⟩ := mem_image.mp hv
    have H := he k
    rw [hk,sub_self,quadraticChar_zero] at H
    fin_cases k <;> norm_num [signs] at H

def first (C : CoreT (F p)) : F p×F p := (C.val 0,C.val 1)
def last (C : CoreT (F p)) : F p×F p := (C.val 2,C.val 3)

theorem good_parts (h3 : p%4=3) (b : PairT (F p)) (C : CoreT (F p)) :
    good C b ↔ first C ∈ (successors b).offDiag ∧ last C ∈ (options b (first C)).offDiag := by
  have hc := C.property
  have h01 := hc.1.ne (by decide : (0:Fin 4)≠1)
  have h23 := hc.1.ne (by decide : (2:Fin 4)≠3)
  have hflip (a z : F p) : (quadraticChar (F p) (z-a))= -(quadraticChar (F p) (a-z)) :=
    TraceMixing.chi_swap (by simpa only [ZMod.card] using h3) z a
  have neg (z a : F p) : chi (z-a)= -1 ↔ quadraticChar (F p) (a-z)=1 := by
    rw [← chi_eq_one_iff,chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) z a]; simp
  have pos (z a : F p) : chi (z-a)=1 ↔ quadraticChar (F p) (a-z)= -1 := by
    rw [chi_eq_one_iff,hflip a z]; omega
  simp only [good,Accepts,neg,pos,first,last,mem_offDiag,successors,mem_filter,mem_univ,true_and,opt,
    hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,and_true]
  tauto

def core {b : PairT (F p)} {a v : F p×F p}
    (ha : a∈(successors b).offDiag) (hv : v∈(options b a).offDiag) : CoreT (F p) := by
  refine ⟨![a.1,a.2,v.1,v.2],?_,(opt.mp (mem_offDiag.mp hv).1).2.2.1,
    (opt.mp (mem_offDiag.mp hv).2.1).2.2.1,(opt.mp (mem_offDiag.mp hv).1).2.2.2,
    (opt.mp (mem_offDiag.mp hv).2.1).2.2.2⟩
  obtain ⟨_,_,haa⟩ := mem_offDiag.mp ha
  obtain ⟨h0,h1,hvv⟩ := mem_offDiag.mp hv
  have ne (z a : F p) (h : quadraticChar (F p) (z-a)=1) : a≠z := by
    intro e; rw [e,sub_self,quadraticChar_zero] at h; norm_num at h
  have h20 := ne _ _ (opt.mp h0).2.2.1
  have h21 := ne _ _ (opt.mp h0).2.2.2
  have h30 := ne _ _ (opt.mp h1).2.2.1
  have h31 := ne _ _ (opt.mp h1).2.2.2
  intro i j e; fin_cases i <;> fin_cases j <;> simp_all

noncomputable def geometry (h3 : p%4=3) (b : PairT (F p)) :
    ↥(odd b) ≃ Σ a : ↥(successors b).offDiag, ↥(options b a.val).offDiag := by
  classical
  have g (C : ↥(odd b)) := (good_parts h3 b C.val).mp ((mem_filter.mp C.property).2)
  exact {
    toFun C := ⟨⟨first C.val,(g C).1⟩,⟨last C.val,(g C).2⟩⟩
    invFun y := ⟨core y.1.property y.2.property,mem_filter.mpr ⟨mem_univ _, (good_parts h3 b _).mpr
      ⟨y.1.property,y.2.property⟩⟩⟩
    left_inv C := by apply Subtype.ext; apply Subtype.ext; funext i; fin_cases i <;> rfl
    right_inv y := by rcases y with ⟨⟨⟨a,b⟩,ha⟩,⟨⟨c,d⟩,hc⟩⟩; rfl }

theorem expansion (h3 : p%4=3) (b : PairT (F p)) (f : F p×F p→ℕ) :
    ∑ C∈odd b,f (first C)=∑ a∈(successors b).offDiag,(options b a).offDiag.card*f a := by
  classical
  calc
    _ = ∑ C : ↥(odd b),f (first C.val) := (Finset.sum_coe_sort _ _).symm
    _ = ∑ y : (Σ a : ↥(successors b).offDiag, ↥(options b a.val).offDiag), f y.1.val :=
      Fintype.sum_equiv (geometry h3 b) _ _ (fun _ => rfl)
    _ = ∑ a : ↥(successors b).offDiag, (options b a.val).offDiag.card*f a.val := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl; intro a _
      simp
    _ = _ := Finset.sum_coe_sort _ (fun a => (options b a).offDiag.card*f a)

theorem common_count (h3 : p%4=3) (b : PairT (F p)) :
    4*((successors b).card:ℤ)=(p:ℤ)-3 := by
  have he := TraceMixing.card_common_out (F:=F p) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by simpa only [ZMod.card] using h3) b.property
  simpa only [successors,ZMod.card] using he

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Odd
