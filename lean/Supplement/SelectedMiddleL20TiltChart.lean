module

public import Supplement.SelectedMiddleL20Chart
public import Sarkozy.PositiveRoots.Chamber
public import Sarkozy.PositiveRoots.ScoreKernel
public import Sarkozy.PartV.CoherentChamberOperator

/-! The paper’s pair-score chart and coherent dictionary use the same two
six-vertex halves as the selected reweighted chamber operators. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Finset Sarkozy.L20Cap Sarkozy.PartV Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots
open Sarkozy.PartV.CoherentDictionary

variable {p : ℕ} [Fact p.Prime]
abbrev Full (p : ℕ) [Fact p.Prime] := CoreT (ZMod p) × PairT (ZMod p)

def vertex (j : Fin 3) (l : Fin 2) : Half := (BlockAdapter.recordHalfEquiv (Fin 2)).symm (j,l)

def halfPairs {F : Type*} (x : Half → F) (j : Fin 3) : F × F := (x (vertex j 0),x (vertex j 1))

omit [Fact p.Prime] in
theorem glue_pairs (x y : Half → ZMod p) :
    cut.glue x y = joinChamber (halfPairs x) (halfPairs y) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

def objects (x : Full p) : Fin 3 → ZMod p × ZMod p :=
  ![(x.1.val 0,x.1.val 1), x.2.val, (x.1.val 2,x.1.val 3)]

theorem physical_objects (x : Full p) : halfPairs (physical x) = objects x := by
  have e : ∀ j l, vertex j l = slot (![![0,1],![2,3],![4,5]] j l) := by decide +kernel
  funext j
  simp only [halfPairs,e,physical,carry,Equiv.symm_apply_apply]
  fin_cases j <;> rfl

theorem glue_physical (x y : Full p) :
    cut.glue (physical x) (physical y) = joinChamber (objects x) (objects y) := by
  rw [glue_pairs,physical_objects,physical_objects]

theorem glue_dictionary (x y : Full p) :
    cut.glue (physical x) (physical y) = chamberConfiguration (labels x) (labels y) := by
  rw [glue_physical]
  funext v
  rcases chamberVertices_cover v with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [chamberConfiguration,join_chamber_left]
    fin_cases i <;> rfl
  · rw [chamberConfiguration,join_chamber_right]
    fin_cases i <;> rfl

noncomputable def score (j : Fin 3) (x y : Full p) := chamberScore j (objects x) (objects y)

theorem physical_score (j : Fin 3) (x y : Full p) :
    rootScore p j (cut.glue (physical x) (physical y)) = score j x y := by
  rw [glue_physical,rootScore_joinChamber]; rfl

theorem score_swap (j : Fin 3) (x y : Full p) : score j y x = score (Fin.rev j) x y :=
  chamberScore_swap j _ _

theorem individual_weight (u : ℚ) (x y : Full p) :
    individualWeight p u (cut.glue (physical x) (physical y)) =
      1+2*(u:ℝ)*etaBar score x y+(u:ℝ)^2*sqMean score x y := by
  unfold individualWeight
  simp only [physical_score]
  exact individual_weight_eq score _ _ _

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem weighted_mass (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p)) (w : (ZMod 6 × Fin 2 → ZMod p) → ℝ) :
    kmass (halfLaw h6) (fun x y => K0 x y * w (cut.glue (physical x) (physical y))) =
      Z0 h6*(graphLaw cut.G hn).expect w := by
  have H := cut.expect_halves hn (fun x y => w (cut.glue x y))
  simp only [cut.glue_halves] at H
  have e := (eq_div_iff (cut.cutZ_pos hn).ne').mp H
  rw [←normalizer h3 hn h6]
  calc _ = (2:ℝ)^16 * ((cut.halfLaw hn).product (cut.halfLaw hn)).expect (fun v =>
             cut.cutK v.1 v.2 * w (cut.glue v.1 v.2)) := by
         rw [FiniteLaw.expect_product,←FiniteLaw.expect_const_mul,expect hn h6]
         apply FiniteLaw.expect_congr; intro x
         simp only [Function.comp_apply]
         rw [←FiniteLaw.expect_const_mul,expect hn h6]
         apply FiniteLaw.expect_congr; intro y
         simp only [Function.comp_apply]
         rw [←mul_assoc,←raw h3]; rfl
       _ = _ := by rw [←e]; ring

theorem normalized_individual (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p)) (u : ℚ) (x y : Full p) :
    tiltKernel (halfLaw h6) (cutT h6) score (sqMean score) (u:ℝ) x y =
      BlockInputs.wKer cut hn (individualWeight p u) (physical x) (physical y) := by
  let w := individualWeight p u
  let ν := halfLaw h6
  have hZ : 0 < Z0 h6 := by rw [←normalizer h3 hn h6]; positivity [cut.cutZ_pos hn]
  have hN : tiltNum (cutT h6) score (sqMean score) (u:ℝ) = fun a b =>
      (Z0 h6)⁻¹ * (K0 a b * w (cut.glue (physical a) (physical b))) := by
    funext a b
    dsimp only [w,tiltNum,cutT]
    rw [individual_weight]; ring
  have hM : kmass ν (tiltNum (cutT h6) score (sqMean score) (u:ℝ)) = (graphLaw cut.G hn).expect w := by
    rw [hN,kmass_smul,weighted_mass h3 hn h6 w,←mul_assoc,inv_mul_cancel₀ hZ.ne',one_mul]
  unfold tiltKernel
  rw [hM,hN]
  change _ = w _ * cut.cutK _ _ / (cut.cutZ hn * (graphLaw _ hn).expect w)
  dsimp only
  rw [←raw h3 x y,←normalizer h3 hn h6]
  change ((2^16*cut.cutZ hn)⁻¹*(2^16*cut.cutK (physical x) (physical y)*w _))/_=_
  simp only [mul_inv_rev,div_eq_mul_inv]
  norm_num
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
