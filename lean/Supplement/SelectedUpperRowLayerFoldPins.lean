module

public import Supplement.SelectedUpperRowLayerFoldCollision
public import Sarkozy.JointRows.AllowedProduct
public import Sarkozy.JointRows.LawEquiv

/-! The strict uniform reference for the reserved layer fold. Before
conditioning on injectivity its six coordinates are independent Paley cells. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.UpperRecords Sarkozy.Peyre
open LayerCycles (Y M Site edge prev next)
variable {p : ℕ} [Fact p.Prime]

abbrev Flat (p : ℕ) := Fin 6 → ZMod p

def reindex (p : ℕ) : (I→ZMod p) ≃ Flat p := Equiv.arrowCongr order (Equiv.refl _)
def flatten (b : Y p) : Flat p := fun i=>b (order.symm i).1 (order.symm i).2

def before (b : Y p) (i : Fin 6) := b (order.symm i).1 (prev (order.symm i).2)
def after (b : Y p) (i : Fin 6) := b (order.symm i).1 (next (order.symm i).2)

def pins (b : Y p) (i : Fin 6) (v : ZMod p) : ℤ :=
  if v=before b i then 1 else if v=after b i then -1 else 0

omit [Fact p.Prime] in
theorem pin_signs (b : Y p) (i : Fin 6) (u : ZMod p) :
    pins b i u=0 ∨ pins b i u=1 ∨ pins b i u= -1 := by unfold pins; split <;> first | (split <;> simp) | simp

omit [Fact p.Prime] in
theorem pin_mem (b : Y p) (i : Fin 6) (u : ZMod p) (h : pins b i u≠0) : u∈M b := by
  by_cases l : u=before b i
  · exact l ▸ mem_image_of_mem _ (mem_univ ((order.symm i).1,prev (order.symm i).2))
  by_cases r : u=after b i
  · exact r ▸ mem_image_of_mem _ (mem_univ ((order.symm i).1,next (order.symm i).2))
  exact (h (by simp [pins,l,r])).elim

theorem pin_count (b : Y p) (i : Fin 6) : pinCount (pins b) i≤2 := by
  have h : pinRoots (pins b) i ⊆ {before b i,after b i} := by
    intro u hu
    by_contra n
    simp only [mem_insert,mem_singleton,not_or] at n
    exact (mem_filter.mp hu).2 (by simp [pins,n.1,n.2])
  exact (card_le_card h).trans (card_le_two ..)

omit [Fact p.Prime] in
theorem middle_card (b : Y p) : (M b).card≤6 := card_image_le.trans (by decide : (univ:Finset I).card≤6)

theorem cell (b : Y p) (hb : Function.Injective (fun i : I=>b i.1 i.2)) (i : Fin 6) :
    pinAllowed (M b) (pins b) i = LayerCycles.allowed b (order.symm i).1 (order.symm i).2 := by
  have ne : before b i ≠ after b i := fun e=>
    (by decide : ∀ j : Fin 3,prev j≠next j) _ (congrArg Prod.snd
      (@hb ((order.symm i).1,prev (order.symm i).2) ((order.symm i).1,next (order.symm i).2) e))
  ext u
  have reverse : ((-1:ℤ):ZMod p)*(u-after b i)=after b i-u := by push_cast; ring
  simp only [pinAllowed,LayerCycles.allowed,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨n,conditions⟩
    refine ⟨n,?_,?_⟩
    · simpa [pins,before,edge] using conditions (before b i) (by simp [pins])
    · have h := conditions (after b i) (by simp [pins,ne.symm])
      change quadraticChar (ZMod p) (after b i - u)=1
      rw [show pins b i (after b i)= -1 by simp [pins,ne.symm]] at h
      rwa [reverse] at h
  · rintro ⟨n,l,r⟩
    refine ⟨n,?_⟩
    intro v hv
    by_cases a : v=before b i
    · subst v; simpa [pins,before,edge] using l
    by_cases d : v=after b i
    · subst v; change quadraticChar (ZMod p) (after b i-u)=1 at r
      rw [show pins b i (after b i)= -1 by simp [pins,a]]
      rwa [reverse]
    exact (hv (by simp [pins,a,d])).elim

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun i : I=>b i.1 i.2))

noncomputable abbrev prodRef := blockLaw (coord hp h3 W b hb)

theorem injective_mass : 1-1/1000000 ≤ prob (prodRef hp h3 W b hb) Function.Injective := by
  have h := Cuts.prob_injective_ge (coord hp h3 W b hb) (κ:=(4001/1000:ℝ))
    (fun i u=>by simpa only [ZMod.card] using LayerCycles.coord_density hp h3 W b hb i.1 i.2 u)
  simp only [ZMod.card] at h
  have c : (Fintype.card I).choose 2=15 := by decide
  rw [c] at h
  have pp : (10:ℝ)^14≤p := by exact_mod_cast hp
  have d : 15*((4001/1000:ℝ)/p)≤1/1000000 := by
    rw [←mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ)<p)]
    linarith
  push_cast at h
  exact (by linarith only [d] : 1-1/1000000≤1-15*((4001/1000:ℝ)/p)).trans h

theorem injective_pos : 0 < prob (prodRef hp h3 W b hb) Function.Injective :=
  (by norm_num : (0:ℝ)<1-1/1000000).trans_le (injective_mass hp h3 W b hb)

noncomputable abbrev strictRef :=
  Peyre.condLaw (prodRef hp h3 W b hb) Function.Injective (injective_pos hp h3 W b hb)

noncomputable abbrev flatRef := lawEquiv (strictRef hp h3 W b hb) (reindex p)

theorem strict_star : PerpBound (flatRef hp h3 W b hb) (Coll.starKer sign) ((1544/100)*(√(p:ℝ))⁻¹) := by
  let K := fun (x y : I→ZMod p)=>Coll.starKer sign (reindex p x) (reindex p y)
  apply perpBound_lawEquiv
  intro f g hf hg
  have s : PerpBound (prodRef hp h3 W b hb) K ((1543/100)*(√(p:ℝ))⁻¹) := selected_reference hp h3 W b hb
  rw [Restrict.kf_eq_kernelForm]
  have sk : ∀ f g, (prodRef hp h3 W b hb).expect f=0 → (prodRef hp h3 W b hb).expect g=0 → |Cuts.kernelForm (prodRef hp h3 W b hb) (prodRef hp h3 W b hb) K f g| ≤ ((1543/100)*(√(p:ℝ))⁻¹)*nrm (prodRef hp h3 W b hb) f*nrm (prodRef hp h3 W b hb) g := by
    intro f g hf hg; rw [← Restrict.kf_eq_kernelForm]; exact s f g hf hg
  have H := Cuts.restriction_centred_I0 (prodRef hp h3 W b hb) (prodRef hp h3 W b hb)
    Function.Injective Function.Injective (injective_pos hp h3 W b hb) (injective_pos hp h3 W b hb)
    (by norm_num : (0:ℝ)<1-1/1000000) (injective_mass hp h3 W b hb) (injective_mass hp h3 W b hb)
    K (by positivity : 0≤(1543/100)*(√(p:ℝ))⁻¹) sk f g hf hg
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1-1/1000000)]
  nlinarith only [inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
