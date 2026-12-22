module

public import Supplement.PhysicalUpperStrictStarLaw
public import Supplement.PhysicalUpperStrictNonstars
public import Sarkozy.JointRows.StarEquiv

/-! Decompose the six uncorrected factors of each physical SS record into its
constant, twelve stars, and the fifty-one nonstars on injective halves. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict

open Finset Sarkozy.PositiveRoots Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Cuts Sarkozy.Recentering
open Sarkozy.Influence (chiR)
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles

private def ssSigns (a b : Fin 3) : ℤ := if a=b then 0 else 1
private def number : Fin 3 ≃ Star.Idx where
  toFun i := (i,0)
  invFun z := z.1
  left_inv _ := rfl
  right_inv z := by obtain ⟨i,j⟩ := z; fin_cases j; rfl

private def queryPair (φ : Pattern) (e : Fin 3 × Fin 3) : Position × Position :=
  ((source φ,e.1),(target φ,e.2))

private theorem query_map : ∀ φ : Pattern, querySet φ=(Coll.pairSet ssSigns).image (queryPair φ) := by decide +kernel
private theorem chart_nonstars : Sarkozy.Extraction.nonstars (Coll.pairSet ssSigns)=Layer.masks51 := by decide +kernel

noncomputable def soft {p : ℕ} [Fact p.Prime] (φ : Pattern) (x y : Half (ZMod p)) : ℝ :=
  ∏ q∈querySet φ, (1+chiR (y q.2-x q.1))

private theorem ssSign {p : ℕ} [Fact p.Prime] (a b : Fin 3) :
    characterSigns (p:=p) ssSigns a b= (Sarkozy.PartVLaws.FieldGraphs.RowCase.FE1.coefficients (p:=p)) (number a) (number b) := by
  rw [Star.signs]
  change _=if a=b then 0 else 1
  by_cases h : a=b <;> simp [characterSigns,ssSigns,h,PaleyGauss.chiR]

private theorem character_at {p : ℕ} [Fact p.Prime] (e : Fin 3 × Fin 3)
    (he : e∈Coll.pairSet ssSigns) (x y : Fin 3 → ZMod p) :
    ExtractionK.chiPair ssSigns e x y=chiR (y e.2-x e.1) := by
  have hn : ssSigns e.1 e.2≠0 := (mem_filter.mp he).2
  have hs : ssSigns e.1 e.2=1 := by unfold ssSigns at hn ⊢; split <;> simp_all
  simp [ExtractionK.chiPair,hs,chiR]

/-- The decomposition uses the actual queried pairs and the same star and nonstar
operators whose norms were proved separately. -/
theorem soft_eq {p : ℕ} [Fact p.Prime] (φ : Pattern) (x y : Half (ZMod p)) :
    soft φ x y = 1 + Star.star p (Star.pack x (source φ)) (Star.pack y (target φ)) +
      ∑ M∈Layer.masks51, ssTerm M (readActive (source φ) x) (readActive (target φ) y) := by
  let a := readActive (source φ) x
  let b := readActive (target φ) y
  have inj : Function.Injective (queryPair φ) := fun _ _ h => Prod.ext (congrArg (fun e => e.1.2) h) (congrArg (fun e => e.2.2) h)
  have eq : soft φ x y=∏ e∈Coll.pairSet ssSigns, (1+ExtractionK.chiPair ssSigns e a b) := by
    rw [soft,query_map,prod_image inj.injOn]
    apply prod_congr rfl
    intro e he
    rw [character_at e he]
    rfl
  rw [eq,Coll.expansion,starKer_eq_characterStar,Star.star,starKernel_equiv number]
  have coef : (fun i j => Sarkozy.PartVLaws.FieldGraphs.RowCase.FE1.coefficients (p:=p) (number i) (number j))=
      characterSigns (p:=p) ssSigns := funext fun i => funext fun j => (ssSign i j).symm
  rw [coef]
  rw [show Star.pack x (source φ) ∘ number=a from rfl,show Star.pack y (target φ) ∘ number=b from rfl]
  apply congrArg (fun t : ℝ => (1+starKernel (characterSigns ssSigns) (sets2 (Fin 3)) a b)+t)
  unfold Coll.nsKer
  rw [←chart_nonstars]
  apply sum_congr rfl; intro M hM
  apply prod_congr rfl; intro e he
  exact character_at e ((mem_powerset.mp (mem_filter.mp hM).1) he) a b

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
