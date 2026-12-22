module

public import Supplement.SelectedUpperRowLayerCycleCounts
public import Supplement.SelectedUpperRowLayerCycleProduct

/-! The common product reference on one rotation orbit. Distinct sites
lie in disjoint Paley cells. Each admissible label has density at most 4.001. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

def sign (i j : Fin 3) : ℤ := if j=next i then 1 else if i=next j then -1 else 0
theorem signs : ∀i j,sign i j=0 ∨ sign i j=1 ∨ sign i j= -1 := by decide
def allowed (b : Y p) (t : Fin 2) (j : Fin 3) := univ.filter (Site b t j)

theorem allowed_card (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2) (j : Fin 3) :
    (p:ℝ)/4-7≤(allowed b t j).card ∧ ((allowed b t j).card:ℝ)≤p/4+1 := by
  let a := prev j
  let d := next j
  have ad : b t a≠b t d := fun e=>(by decide : ∀ i:Fin 3,prev i≠next i) j (congrArg Prod.snd (@hb (t,a) (t,d) e))
  let v : Fin 2→ZMod p := ![b t a,b t d]
  let s : Fin 2→ℤ := ![1,-1]
  have I : Function.Injective v := by intro i k e;fin_cases i <;> fin_cases k <;> first | rfl | exact (ad e).elim | exact (ad e.symm).elim
  have C := extension_bounds W v I s (fun i=>by fin_cases i <;> decide) (M b)
    (fun i=>by fin_cases i <;> exact mem_image_of_mem _ (mem_univ (t,_)))
  have eq : allowed b t j=admissible v s (M b) := by
    ext u
    simp only [allowed,admissible,mem_filter,mem_univ,true_and,Site]
    constructor
    · rintro ⟨n,f,g⟩;refine ⟨n,?_⟩;intro i;fin_cases i
      · exact f
      · change quadraticChar (ZMod p) (u-b t d)= -1
        have R := ReservedFold.chi_rev h3 u (b t d)
        change quadraticChar (ZMod p) (b t d-u)=1 at g; omega
    · rintro ⟨n,h⟩
      refine ⟨n,h 0,?_⟩
      have R := ReservedFold.chi_rev h3 u (b t d)
      have g : quadraticChar (ZMod p) (u-b t d)= -1 := h 1
      change quadraticChar (ZMod p) (b t d-u)=1;omega
  rw [←eq] at C
  norm_num [gradedA,gradedB,ZMod.card] at C
  have hM : ((M b).card:ℝ)≤6 := by exact_mod_cast (card_image_le.trans (by decide : (univ:Finset (Fin 2×Fin 3)).card≤6) : (M b).card≤6)
  constructor <;> linarith [C.1,C.2]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
  (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2)
include hp h3 W hb in
theorem allowed_pos (j : Fin 3) : (allowed b t j).Nonempty := by
  have high : (10:ℝ)^14≤p := by exact_mod_cast hp
  exact card_pos.mp (Nat.cast_pos.mp (show (0:ℝ)<(allowed b t j).card by linarith [(allowed_card h3 W b hb t j).1]))

noncomputable abbrev coord (j : Fin 3) := Coll.unifOn (allowed b t j) (allowed_pos hp h3 W b hb t j)
noncomputable abbrev ref := blockLaw (coord hp h3 W b hb t)

theorem coord_density (j : Fin 3) (u : ZMod p) : (coord hp h3 W b hb t j).weight u≤(4001/1000)/(p:ℝ) := by
  have high : (10:ℝ)^14≤p := by exact_mod_cast hp
  have h := (allowed_card h3 W b hb t j).1
  change (if u∈allowed b t j then ((allowed b t j).card:ℝ)⁻¹ else 0)≤_
  split
  · rw [←one_div,div_le_div_iff₀ (by linarith : (0:ℝ)<(allowed b t j).card) (by linarith : (0:ℝ)<p)];linarith
  · positivity

theorem no_overlap (i j : Fin 3) (h : i≠j) (u : ZMod p) (u₁ : (coord hp h3 W b hb t i).weight u≠0) :
    (coord hp h3 W b hb t j).weight u=0 := by
  apply ite_eq_right;intro jmem
  have imem : u∈allowed b t i := by by_contra hn;exact u₁ (ite_eq_right hn)
  exact site_disjoint h3 h (mem_filter.mp imem).2 (mem_filter.mp jmem).2

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
