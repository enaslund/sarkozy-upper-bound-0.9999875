module

public import Supplement.SelectedUpperRowLayerCycleLaw
public import Sarkozy.JointRows.PinnedCoordinateMeans

/-! The Paley conditional mean at every charged site of a rotation
triple is at most 1024/√p by the two-pin character estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem coord_mean (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2) (i j : Fin 3) (u : ZMod p)
    (hu : (coord hp h3 W b hb t i).weight u≠0) :
    |mchi (coord hp h3 W b hb t j) u|≤1024*(√(p:ℝ))⁻¹ := by
  let a := prev j
  let d := next j
  have ad : b t a≠b t d := fun e=>(by decide : ∀ i:Fin 3,prev i≠next i) j (congrArg Prod.snd (@hb (t,a) (t,d) e))
  let v : Fin 2→ZMod p := ![b t a,b t d]
  let s : Fin 2→ℤ := ![1,-1]
  have I : Function.Injective v := by intro k l e;fin_cases k <;> fin_cases l <;> first | rfl | exact (ad e).elim | exact (ad e.symm).elim
  have ht : u∈allowed b t i := by by_contra n;exact hu (ite_eq_right n)
  have M6 : (M b).card≤6 := card_image_le.trans (by decide : (univ:Finset (Fin 2×Fin 3)).card≤6)
  have C := PinCoordinate.character_sum_small W v I s (fun k=>by fin_cases k <;> decide) (M b)
    (fun k=>by fin_cases k <;> exact mem_image_of_mem _ (mem_univ (t,_))) (by decide) (by omega) u (mem_filter.mp ht).2.1
  have eq : allowed b t j=admissible v s (M b) := by
    ext w
    simp only [allowed,admissible,mem_filter,mem_univ,true_and,Site]
    constructor
    · rintro ⟨n,f,g⟩;refine ⟨n,?_⟩;intro k;fin_cases k
      · exact f
      · change quadraticChar (ZMod p) (w-b t d)= -1
        have R := ReservedFold.chi_rev h3 w (b t d)
        change quadraticChar (ZMod p) (b t d-w)=1 at g; omega
    · rintro ⟨n,h⟩
      refine ⟨n,h 0,?_⟩
      have R := ReservedFold.chi_rev h3 w (b t d)
      have g : quadraticChar (ZMod p) (w-b t d)= -1 := h 1
      change quadraticChar (ZMod p) (b t d-w)=1;omega
  rw [←eq] at C
  apply (PinCoordinate.mchi_unifOn_le _ _ _).trans
  rw [div_le_iff₀ (by exact_mod_cast (allowed_pos hp h3 W b hb t j).card_pos)]
  have high : (10:ℝ)^14≤p := by exact_mod_cast hp
  have low : (p:ℝ)/8≤(allowed b t j).card := by linarith [(allowed_card h3 W b hb t j).1]
  have p0 : 0<√(p:ℝ) := Real.sqrt_pos.mpr (by linarith)
  norm_num only [Fintype.card_fin,Nat.reducePow] at C
  have P := mul_le_mul_of_nonneg_left low (inv_nonneg.mpr p0.le)
  have v' : (√(p:ℝ))⁻¹*(p:ℝ)=√(p:ℝ) := by
    apply (mul_right_inj' p0.ne').mp
    rw [←mul_assoc,mul_inv_cancel₀ p0.ne',one_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  nlinarith only [P,v',C]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
