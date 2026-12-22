module

public import Supplement.SelectedMiddleRootTiltGates
public import Supplement.SelectedMiddleRootTiltTriangles

/-! Reduction of the six individual-square layer caps to the raw quadratic form
and centered row of the part of the physical numerator containing a nonempty
cross contribution. Both tests are on the actual injective half law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed

open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings Sarkozy.PartV
  Sarkozy.RecordInduction.Selected

/-- The two remaining unnormalized estimates for a selected individual square.
The half measure, kernel, and prices are specified by the selected piece. -/
def ResidualEstimates (j : Fin 6) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f : (L21.Half → ZMod p) → ℝ),
    let μ := L21.cut.halfLaw hn
    let E := remainder (p:=p) (coefficient j)
    |kernelForm μ μ E f f| ≤ (opPrice j:ℝ)*(1/Real.sqrt (p:ℝ))*nrm μ f^2 ∧
    (μ.expect f=0 → |kernelForm μ μ E f (fun _ => 1)|≤(rowPrice j:ℝ)*(1/(p:ℝ))*nrm μ f)

theorem individual_cap (j : Fin 6) {p : ℕ} [Fact p.Prime] (hp : pieceStart (piece j)≤p)
    (h3 : p%4=3) (w : WeilBound (ZMod p)) (d : Target.FourCycle)
    (hE : ResidualEstimates j p) : AtPrime (piece j) .layer p := by
  change ∀ (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f : (L21.Half → ZMod p) → ℝ),
    -((params (piece j) .layer).g*(Real.sqrt (p:ℝ))⁻¹)*nrm (L21.cut.halfLaw hn) f^2 ≤
      kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (BlockInputs.wKer L21.cut hn (weight p (root (piece j)))) f f ∧
    kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (BlockInputs.wKer L21.cut hn (weight p (root (piece j)))) f f ≤
      (1+((params (piece j) .layer).B:ℝ)/p)*nrm (L21.cut.halfLaw hn) f^2
  intro hn f
  let μ := L21.cut.halfLaw hn
  let u := coefficient j
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let U : ℝ := opPrice j
  let V : ℝ := rowPrice j
  let m : ℝ := massFloor j
  let β : ℝ := beta j
  let N := numerator (p:=p) (.individual u)
  let M := kmass μ N
  let K := Layer.cutOp μ N
  obtain ⟨hU',hV',_,_,hm',hβ',hg',hB'⟩ := gates j
  have hU : 0≤U := by dsimp only [U]; exact_mod_cast hU'
  have hV : 0≤V := by dsimp only [V]; exact_mod_cast hV'
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast hm'
  have hβ : β<1 := by dsimp only [β]; exact_mod_cast hβ'
  have hg : U/m≤((params (piece j) .layer).g:ℝ) := by dsimp only [U,m]; exact_mod_cast hg'
  have hB : (Q j:ℝ)*(V/m)^2/(1-β) ≤ ((params (piece j) .layer).B:ℝ) := by dsimp only [V,m,β]; exact_mod_cast hB'
  have hmass : m≤M := actual_mass j hp h3 w hn
  have hM := hm.trans_le hmass
  obtain ⟨hu,_,hp30⟩ := individual_parameters _ (selected_root j)
  have hu0 : 0≤(u:ℝ) := by dsimp only [u]; exact_mod_cast hu
  obtain ⟨hq0,hq,hr0,_,_⟩ := Layer.qr_of_ge (show (2:ℝ)^30≤p by exact_mod_cast hp30.trans hp)
  obtain ⟨hqQ,hrR⟩ := ranges j hp
  have hsplit (a b : (L21.Half → ZMod p) → ℝ) : kernelForm μ μ N a b =
      kernelForm μ μ (base u) a b + kernelForm μ μ (remainder u) a b := by
    rw [show N = _ from funext fun x => funext fun y => numerator_split u x y,Layer.kernelForm_add_kernel]
  have hnorm (a b : (L21.Half → ZMod p) → ℝ) : kernelForm μ μ K a b = kernelForm μ μ N a b / M :=
    Layer.kernelForm_div_const μ μ N M a b
  have hcmp {X : ℝ} (hX : 0≤X) : X/M ≤ X/m := div_le_div_of_nonneg_left hX hm hmass
  rw [selected_root j]
  have hKdef : BlockInputs.wKer L21.cut hn (weight p (.individual (coefficient j))) = K :=
    (cutOp_eq_wKer (.individual u) hn).symm
  rw [hKdef]
  constructor
  · change -(_*(Real.sqrt (p:ℝ))⁻¹)*nrm μ f^2 ≤ kernelForm μ μ K f f
    rw [hnorm]; apply (le_div_iff₀ hM).2
    have hgM : U ≤ ((params (piece j) .layer).g:ℝ)*M :=
      ((div_le_iff₀ hm).mp hg).trans (mul_le_mul_of_nonneg_left hmass (inflation _ _).1)
    have hsigned := mul_le_mul_of_nonneg_right hgM (mul_nonneg hr0 (sq_nonneg (nrm μ f)))
    have hlow := (abs_le.mp (hE hn f).1).1
    rw [hsplit]
    change -(U*(1/Real.sqrt (p:ℝ))*nrm μ f^2) ≤ kernelForm μ μ (remainder u) f f at hlow
    simp only [one_div] at hsigned hlow
    linarith only [hsigned,hlow,base_psd u hu μ f]
  · have hrow (a : (L21.Half → ZMod p) → ℝ) (ha : μ.expect a=0) :
        |kernelForm μ μ K a (fun _ => 1)| ≤ q*(V/m)*nrm μ a := by
      rw [hnorm,abs_div,abs_of_pos hM,hsplit,base_centered_row h3 u hn a ha,zero_add]
      calc _ ≤ (V*q*nrm μ a)/M := div_le_div_of_nonneg_right ((hE hn a).2 ha) hM.le
           _ ≤ (V*q*nrm μ a)/m := hcmp (mul_nonneg (mul_nonneg hV hq0) (nrm_nonneg μ a))
           _ = _ := by ring
    have hcen (a : (L21.Half → ZMod p) → ℝ) (ha : μ.expect a=0) :
        kernelForm μ μ K a a ≤ β*nrm μ a^2 := by
      have hbase := (le_abs_self _).trans (base_centered d h3 u hu hn a a ha)
      have hrem := (le_abs_self _).trans (hE hn a).1
      have hconstant : (2*(u:ℝ)+U)*r+(u:ℝ)^2*Layer.c0 q*q ≤
          (2*(u:ℝ)+U)*(radius j:ℝ)+5*(u:ℝ)^2*(Q j:ℝ) := by
        calc _ ≤ (2*(u:ℝ)+U)*(radius j:ℝ)+(u:ℝ)^2*(5*q) := by
               have h₁ := mul_le_mul_of_nonneg_left hrR (show 0≤2*(u:ℝ)+U by positivity)
               have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (c0_le hq) hq0) (sq_nonneg (u:ℝ))
               linarith only [h₁,h₂]
             _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hqQ (show 0≤5*(u:ℝ)^2 by positivity)]
      have hs : kernelForm μ μ N a a ≤
          ((2*(u:ℝ)+U)*(radius j:ℝ)+5*(u:ℝ)^2*(Q j:ℝ))*nrm μ a^2 := by
        rw [hsplit]
        change kernelForm μ μ (base u) a a ≤ (2*(u:ℝ)*r+(u:ℝ)^2*Layer.c0 q*q)*nrm μ a*nrm μ a at hbase
        change _ ≤ U*r*nrm μ a^2 at hrem
        linarith only [hbase,hrem,mul_le_mul_of_nonneg_right hconstant (sq_nonneg (nrm μ a))]
      have hval : β = ((2*(u:ℝ)+U)*(radius j:ℝ)+5*(u:ℝ)^2*(Q j:ℝ))/m := by
        dsimp only [β,beta,m,U,u]; push_cast; rfl
      have hR0 : 0≤(radius j:ℝ) := hr0.trans hrR
      have hQ0 : 0≤(Q j:ℝ) := hq0.trans hqQ
      rw [hnorm,hval]
      exact ((div_le_div_of_nonneg_right hs hM.le).trans (hcmp (by positivity))).trans_eq (by ring)
    have hsym : ∀ x y, K y x = K x y := by
      intro x y
      change Layer.cutOp μ N y x = Layer.cutOp μ N x y
      rw [show Layer.cutOp μ N = _ from cutOp_eq_wKer (.individual u) hn]
      exact BlockInputs.wKer_symm L21.cut hn (layer_flip p (.individual u)) y x
    have h11 : kernelForm μ μ K (fun _=>1) (fun _=>1) = 1 := by
      rw [hnorm,←kmass_eq_kernelForm]; exact div_self hM.ne'
    have henv := envelope_upper μ (kernelForm μ μ K) (kernelForm_symm μ K hsym) h11 hβ hrow hcen f
    have hco : (q*(V/m))^2/(1-β) ≤ ((params (piece j) .layer).B:ℝ)/p := by
      calc _ = q*(q*(V/m)^2/(1-β)) := by ring
           _ ≤ q*((Q j:ℝ)*(V/m)^2/(1-β)) := by
             apply mul_le_mul_of_nonneg_left _ hq0
             exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqQ (sq_nonneg _)) (sub_nonneg.mpr hβ.le)
           _ ≤ q*((params (piece j) .layer).B:ℝ) := mul_le_mul_of_nonneg_left hB hq0
           _ = _ := by dsimp only [q]; ring
    exact henv.trans (mul_le_mul_of_nonneg_right (add_le_add_right hco 1) (sq_nonneg _))

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

/-- The chamber caps, the six physical residual estimates, and the last coherent
layer cap suffice for all 33 two-layer records. -/
structure RefinedTwoLayerEstimates : Prop where
  chamber : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart i≤p → p<pieceStop i → AtPrime i .chamber p
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (Tilt.Resummed.piece j)≤p →
    p<pieceStop (Tilt.Resummed.piece j) → Tilt.Resummed.ResidualEstimates j p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 → AtPrime 32 .layer p

theorem twoLayerPrimeEstimates_of_refined (w : Target.Weil) (m : Target.MovingRoot) (d : Target.FourCycle)
    (h : RefinedTwoLayerEstimates) : TwoLayerPrimeEstimates := by
  intro i p _ h3 hp hstop
  refine ⟨h.chamber i p h3 hp hstop,?_⟩
  by_cases hi : i.val<26
  · exact L21.uniform_cap i hi hp h3 w m
  by_cases hl : i.val=32
  · have e : i=32 := Fin.ext hl
    subst i
    exact h.coherent p h3 hp hstop
  let j : Fin 6 := ⟨i.val-26,by omega⟩
  have e : Tilt.Resummed.piece j=i := Fin.ext (by dsimp only [Tilt.Resummed.piece,j]; omega)
  rw [← e] at hp hstop ⊢
  exact Tilt.Resummed.individual_cap j hp h3 (Labellings.weilBound_of_target w p (by omega)) d (h.individual j p h3 hp hstop)

end Sarkozy.RecordInduction.MiddleRoot
