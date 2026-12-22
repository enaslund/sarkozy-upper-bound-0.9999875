module

public import Supplement.PhysicalSelectedMiddleMatchingPairOrder
public import Supplement.PhysicalSelectedMiddleMatchingTaggedStar

/-! The invariant-outside comparison for the native signed matching pair,
after identifying the identity word as the literal two-fold product of the
two leading physical signed slot laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.Envelopes Sarkozy.RecordExpansion Sarkozy.ClassData Sarkozy.EnvelopeSteps MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

private theorem half_switch (w : Target.Weil) (b c : Blk) (s t : Fin 2) (f : Half b→Half c→ℝ) :
    halfE w b s (fun x=>halfE w c t (f x))=halfE w c t (fun y=>halfE w b s (fun x=>f x y)) := by
  simp only [halfE,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

private theorem join_components {b c : Blk} (x : Half b) (y : Half c) (z : Half b) (q : Half c) :
    reservedCut.join (combine x y) (combine z q)=fun v=>(reservedCut.join x z v,reservedCut.join y q v) := by
  funext v
  unfold ReflectionCut.join
  split <;> rfl

noncomputable def oneLaw (w : Target.Weil) (b : Blk) (s : Bool) : SlotMeasure (Label b) where
  toFun F := halfE w b (orientation s) (fun x=>halfE w b (orientation s) (fun z=>F (reservedCut.join x z)*physicalKernel b s x z))
  map_add' F G := by simp only [halfE,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  map_smul' a F := by
    simp only [halfE,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

theorem one_apply (w : Target.Weil) (b : Blk) (s : Bool) (F : (Slot→Label b)→ℝ) :
    oneLaw w b s F=halfE w b (orientation s) (fun x=>halfE w b (orientation s) (fun z=>F (reservedCut.join x z)*physicalKernel b s x z)) := by
  simp only [oneLaw,LinearMap.coe_mk,AddHom.coe_mk]

theorem native_form (w : Target.Weil) (b : Blk) (s : Bool) (F G : Half b→ℝ) :
    reservedCut.form (oneLaw w b s) F G=nativeLead b (orientation s) F G/radius b := by
  rw [native_kernel w b s F G]
  simp only [ReflectionCut.form,one_apply,reservedCut.join_plus,reservedCut.join_minus]

/-- Tensor identity for every joint test, including nondecomposable functions
of all slots. Both factors are the genuine normalized native leading forms. -/
theorem native_tensor (w : Target.Weil) (b c : Blk) (s t : Bool) (F : (Slot→Label b×Label c)→ℝ) :
    wordLaw w b c s t 0 F=oneLaw w b s (fun a=>oneLaw w c t (fun d=>F (fun v=>(a v,d v)))) := by
  simp only [word_apply,quad,pairE,chamber_identity,one_apply,join_components]
  apply congrArg (halfE w b (orientation s))
  funext x
  rw [half_switch]
  apply congrArg (halfE w b (orientation s))
  funext z
  simp only [halfE,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

private theorem finite_orbit {M : Type} [AddCommGroup M] [Module ℝ M] (l : M→ₗ[ℝ] ℝ) (f : Fin 6→M)
    (h : ∀k,l (f k)=l (f 0)) : l ((1/6:ℝ) • ∑k,f k)=l (f 0) := by
  simp only [map_smul,map_sum,smul_eq_mul,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The original unaveraged physical tensor inherits the orbit comparison
against an invariant exterior. The exterior may be the off-diagonal entry
of the project’s three-factor CP3 bracket. -/
theorem native_exterior (w : Target.Weil) (b c : Blk) (s t : Bool) {B : Type} [Fintype B] [DecidableEq B]
    (ON O : SlotMeasure B) (hO : reservedCut.Bracket ON O ON)
    (hI : ∀k,slotPush (slotEquiv k) O=O) (G : (∀j,pairFam (Label b×Label c) B j)→ℝ) :
    |jointEnergy (wordLaw w b c s t 0) O G|≤jointEnergy (varianceLaw w b c s t) ON G := by
  have hA k : jointEnergy (wordLaw w b c s t k) O G=jointEnergy (wordLaw w b c s t 0) O G := by
    rw [word_slotPush w b c s t k]
    exact jointEnergy_slotPush (slotEquiv k) (wordLaw w b c s t 0) O (hI k) G
  have hE : jointEnergy (orbitLaw w b c s t) O G=jointEnergy (wordLaw w b c s t 0) O G := by
    have hA' k : jointEnergyL (A:=Label b×Label c) O G (wordLaw w b c s t k)=jointEnergyL O G (wordLaw w b c s t 0) := by
      simp only [jointEnergyL_apply,hA]
    have hh := finite_orbit (jointEnergyL (A:=Label b×Label c) (B:=B) O G) (wordLaw w b c s t) hA'
    simpa only [jointEnergyL_apply,orbitLaw] using hh
  rw [←hE]
  exact jointEnergy_P5 reservedCut hO G (reserved_order w b c s t).1 (reserved_order w b c s t).2

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
