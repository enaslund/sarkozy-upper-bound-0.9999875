module

public import Supplement.SelectedUpperRowReservedFoldLosses

/-! Transfer the edge-pair correlation bound to the uniform law on the
actual two outer triples, conditional on the three physical middle pins. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
open Finset Sarkozy.Labellings Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem corr_of_pair (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective b)
    (ν : FiniteLaw (Y p×Y p)) (cν : ℝ) (hν : ∀ z,ν.weight z=if Admissible b z.1 z.2 then cν else 0)
    (hpair : CorrLe (pairLaw hp h3 W b) Prod.fst Prod.snd (2*(√(p:ℝ))⁻¹+(1/100)*(√(p:ℝ))⁻¹^2)) :
    let r := (√(p:ℝ))⁻¹
    let c := 2*r+(1/100)*r^2
    let t := 1-40*r^2
    let d := 40*r^2
    let u := (191/10)*r^2
    CorrLe ν Prod.fst Prod.snd ((c+(d/t)^2+u)/t) := by
  intro r c t d u
  let μ := physicalBase hp h3 W b
  obtain ⟨Z,hZ,H⟩ := proportional hp h3 W b hb ν cν hν
  change ∀ x y,Z*ν.weight (x,y)=μ.weight (x,y)*mark (Admissible b x y) at H
  have rs : r^2=(p:ℝ)⁻¹ := by dsimp only [r]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp' : (10:ℝ)^14 ≤ p := by exact_mod_cast hp
  have qt : 0<t := by
    dsimp only [t]; rw [rs,←div_eq_mul_inv,sub_pos,div_lt_iff₀ (by linarith : (0:ℝ)<p)]; linarith only [hp']
  have hc : 0≤c := by dsimp only [c,r]; positivity
  have hu : 0≤u := by dsimp only [u]; positivity
  have hd : 0≤d := by dsimp only [d]; positivity
  have A := marginal_and_deleted hp h3 W b hb ν Z H
  have bSym (x y : Y p) : μ.weight (x,y)=μ.weight (y,x) := base_symm _ _ _ _
  have vSym (x y : Y p) : ν.weight (x,y)=ν.weight (y,x) := by rw [hν,hν]; exact if_congr (admissible_swap b x y hb) rfl rfl
  have marg (π : FiniteLaw (Y p×Y p)) (hs : ∀ x y,π.weight (x,y)=π.weight (y,x)) (x : Y p) :
      (Thin.right π).weight x=(Thin.left π).weight x := by rw [Thin.left_weight,Thin.right_weight]; exact sum_congr rfl (fun y _=>hs y x)
  have row (x : Y p) (hx : Function.Injective x) : t*(Thin.left μ).weight x≤Z*(Thin.left ν).weight x ∧
      Z*(Thin.left ν).weight x≤(t+d)*(Thin.left μ).weight x := by
    obtain ⟨a,e⟩ := (A x).1 hx
    rw [show t+d=1 by dsimp only [t,d]; ring,one_mul,show t=1-40/(p:ℝ) by dsimp only [t]; rw [rs,div_eq_mul_inv]]
    exact ⟨a,e⟩
  have del (x : Y p) : (∑ y,Thin.removed μ ν Z Function.Injective Function.Injective x y)≤u*(Thin.left μ).weight x := by
    rw [show u=(191/10)/(p:ℝ) by dsimp only [u]; rw [rs]; ring]; exact (A x).2
  apply Thin.corr μ ν Function.Injective Function.Injective hc hu hZ qt hd (base_corr _ _ hc hpair)
  · intro x y; rw [H]; by_cases a : Admissible b x y <;> simp [mark,a,μ.nonneg]
  · intro x y h; rw [hν,ite_eq_right]; intro a
    obtain ⟨_,I,K,_⟩ := (admissible_iff b x y hb).mp a
    exact h ⟨I,not_not.mp (K ∘ (inside_iff y).mpr)⟩
  · exact row
  · intro y hy; rw [marg μ bSym,marg ν vSym]; exact row y hy
  · exact del
  · intro y; rw [marg μ bSym]
    apply LE.le.trans (le_of_eq _) (del y)
    apply sum_congr rfl; intro x _; unfold Thin.removed; rw [bSym x y,vSym x y]; by_cases X : Function.Injective x <;> by_cases Y : Function.Injective y <;> simp [X,Y]

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
