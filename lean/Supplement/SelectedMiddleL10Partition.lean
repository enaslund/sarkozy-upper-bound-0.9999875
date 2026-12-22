module

public import Sarkozy.MiddlePrimeInputs.StepLower
public import Sarkozy.MiddlePrimeInputs.Orders
public import Sarkozy.SpectralD.CxNonstar

/-! The four compressed nonstar classes of the one-layer middle chamber cut.
The vertices below are elements of the physical half of L10. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10

open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings
open Sarkozy.MiddleCertificates Sarkozy.MiddlePrimeInputs

noncomputable abbrev cut := MidCut.l10.data
abbrev Half := MidCut.l10.data.cut.Half
abbrev Edge := Half × Half
abbrev ClassDatum := Finset Edge × Finset Edge

noncomputable abbrev v (i : Fin 3) : Half := halfAt10 i
noncomputable abbrev edge (i j : Fin 3) : Edge := (v i,v j)

noncomputable def witness (i : Fin 4) : Fin 2 → Edge :=
  ![![edge 1 0,edge 0 1], ![edge 1 0,edge 2 1],
    ![edge 0 1,edge 1 2], ![edge 2 1,edge 1 2]] i

noncomputable def datum (i : Fin 4) : ClassDatum :=
  (univ.image (witness i), ![∅, {edge 0 1}, {edge 1 0}, {edge 1 0,edge 0 1}] i)

noncomputable def coverX (i : Fin 4) : Finset Half := ![{v 2}, ∅, {v 2}, ∅] i
noncomputable def coverZ (i : Fin 4) : Finset Half := ![{v 2}, {v 2}, ∅, {v 0}] i

def bucket (i : Fin 4) : ℕ := ![4,4,4,3] i
def exponent (i : Fin 4) : ℕ := ![4,2,2,1] i

noncomputable def partition : Finset ClassDatum := univ.image datum

theorem physical_edges : cut.crossPairs = {edge 1 0, edge 0 1, edge 2 1, edge 1 2} := by
  decide +kernel

private theorem valid : ∀ i, IsClassDatum cut.crossPairs (datum i) := by
  unfold IsClassDatum
  decide +kernel

private theorem separated : ∀ i j : Fin 4, i ≠ j →
    Disjoint (cls cut.crossPairs (datum i).1 (datum i).2)
      (cls cut.crossPairs (datum j).1 (datum j).2) := by
  decide +kernel

theorem exact_partition : IsExactPartition cut.crossPairs partition (nonstars cut.crossPairs) := by
  refine ⟨?_,?_,?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact valid i
  · intro c hc d hd hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    exact separated i j fun h => hne (congrArg datum h)
  · decide +kernel

theorem class_sizes : ∀ i : Fin 4, (cls cut.crossPairs (datum i).1 (datum i).2).card =
    ![4,2,2,1] i := by decide +kernel

theorem witnesses (i : Fin 4) : IsWitness cut.crossPairs (datum i).1 (datum i).2 (witness i) := by
  constructor <;> revert i <;> decide +kernel

theorem covers (i : Fin 4) : IsCover cut.crossPairs (datum i).1 (datum i).2 (witness i)
    (coverX i) (coverZ i) := by
  constructor <;> revert i <;> decide +kernel

noncomputable abbrev freeEdges (i : Fin 4) := cut.crossPairs \ ((datum i).1 ∪ (datum i).2)

theorem exponents : ∀ i : Fin 4, cmpEx cut.halfGraph (freeEdges i) (witV (witness i))
    (witW (witness i)) (coverX i) (coverZ i) = exponent i := by decide +kernel

/-- Only the matched diagonal is present in the four witness rectangles. -/
theorem acyclic (i : Fin 4) : IsAcyclicWitness (witnessIdx (datum i).1 (witness i)) := by
  have diag : ∀ j : Fin 4, ∀ k : Fin 2, (k,k) ∈ witnessIdx (datum j).1 (witness j) := by decide +kernel
  apply (isAcyclicWitness_iff (diag i)).mpr
  revert i
  decide +kernel

private def average (n : ℕ) : ℚ := (2^(n+1)-1)/(n+1)

private noncomputable def costQ (i : Fin 4) : ℚ :=
  let G := cut.halfGraph
  let F := freeEdges i
  let X := coverX i
  let Z := coverZ i
  let U := univ \ (witV (witness i) ∪ X)
  let T := univ \ (witW (witness i) ∪ Z)
  (∑ a ∈ X, (2:ℚ)^cmpHx F a * average (nbrCount G X a)) +
    (∑ a ∈ U, (2:ℚ)^(cmpHx F a + (rowsDeg0 G a - nbrCount G U a)) * average (nbrCount G U a)) +
    (∑ a ∈ Z, (2:ℚ)^cmpHz F a * average (nbrCount G Z a)) +
    (∑ a ∈ T, (2:ℚ)^(cmpHz F a + (rowsDeg0 G a - nbrCount G T a)) * average (nbrCount G T a))

theorem costs (i : Fin 4) : cmpOc cut.halfGraph (freeEdges i) (witV (witness i)) (witW (witness i))
    (coverX i) (coverZ i) = (bucket i : ℝ) := by
  have e : ∀ j : Fin 4, costQ j = (bucket j : ℚ) := by decide +kernel
  have h := congrArg (fun q : ℚ => (q : ℝ)) (e i)
  push_cast [costQ,average] at h
  simpa only [cmpOc,av] using h


private noncomputable def classKernel {p : ℕ} [Fact p.Prime] (i : Fin 4)
    (x y : Half → ZMod p) : ℝ :=
  ∑ S ∈ cls cut.crossPairs (datum i).1 (datum i).2, ∏ e ∈ S, chiPair cut.sgn e x y

private theorem kernel_split {p : ℕ} [Fact p.Prime] (x y : Half → ZMod p) :
    SpectralD.Cx.nsKer cut x y = ∑ i : Fin 4, classKernel i x y := by
  rw [SpectralD.Cx.nsKer_eq,← exact_partition.2.2,sum_biUnion exact_partition.2.1,partition,
    sum_image (show Set.InjOn datum (↑(univ : Finset (Fin 4))) from
      (show Function.Injective datum by decide +kernel).injOn)]
  rfl

/-- The coefficient of the nonstar form on the one-layer chamber half. -/
noncomputable def nonstarPrice (p : ℕ) : ℝ :=
  (Real.sqrt (p:ℝ))⁻¹^2 *
    cmpLambda0 cut.halfGraph cut.sgn p 3 (TraceMixing.coarseErr p 1 3) 2 *
    (8 * Real.exp (cmpGamma p 3 2 * 4) + Real.sqrt 2 * Real.exp (cmpGamma p 3 2 * 3))

/-- The full physical nonstar bilinear form at all middle primes. Its four acyclic
witness rectangles use only the Gauss operator bound and Weil extraction. -/
theorem physical_nonstar {p : ℕ} [Fact p.Prime] (hp : 2^24 ≤ p)
    (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.halfGraph).Nonempty) (f g : (Half → ZMod p) → ℝ) :
    let μ := graphLaw cut.halfGraph hne
    |μ.expect (fun x => f x * μ.expect (fun y => SpectralD.Cx.nsKer cut x y * g y))| ≤
      nonstarPrice p * Real.sqrt (μ.expect (fun x => f x^2)) * Real.sqrt (μ.expect (fun y => g y^2)) := by
  intro μ
  let A := cmpLambda0 cut.halfGraph cut.sgn p 3 (TraceMixing.coarseErr p 1 3) 2
  let γ := cmpGamma p 3 2
  let N := Real.sqrt (μ.expect (fun x => f x^2)) * Real.sqrt (μ.expect (fun y => g y^2))
  have hi (i : Fin 4) :
      |μ.expect (fun x => f x * μ.expect (fun y => classKernel i x y * g y))| ≤
        (Real.sqrt (p:ℝ))⁻¹^2 * A * (Real.sqrt (2^(exponent i)) * Real.exp (γ * bucket i)) * N := by
    have sig : ∀ j : Fin 4, ∀ e ∈ (datum j).1, cut.sgn e.1 e.2 = 1 ∨ cut.sgn e.1 e.2 = -1 := by
      decide +kernel
    have ker := Sarkozy.ExtractionK.IsWitness.rectKer_opBound_acyclic (witnesses i) (by omega : p ≠ 2) cut.sgn (sig i) (acyclic i)
    have h := extraction_compressed_class w cut.halfGraph cut.sgn
      (by decide +kernel) cut.sgn_antisymm hne (show Fintype.card Half ≤ 3 by decide +kernel)
      (fun j => hehat_mid .l10 j) (hehat1_mid .l10 hp) (Δ := 2) (by decide +kernel)
      cut.crossPairs (datum i).1 (datum i).2 (by decide +kernel) (valid i) (witness i)
      (witnesses i) (coverX i) (coverZ i) (covers i) (show (0:ℝ) ≤ 1 by norm_num) (by simpa [ZMod.card,witV,witW] using ker) f g
    rw [exponents,costs,ZMod.card] at h
    unfold classKernel
    convert h using 1
    dsimp [A,γ,N,μ,vD0,vN]
    ring
  have split : μ.expect (fun x => f x * μ.expect (fun y => SpectralD.Cx.nsKer cut x y * g y)) =
      ∑ i : Fin 4, μ.expect (fun x => f x * μ.expect (fun y => classKernel i x y * g y)) := by
    simp_rw [kernel_split,sum_mul,FiniteLaw.expect_sum,mul_sum,FiniteLaw.expect_sum]
  rw [split]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hi i).trans_eq ?_)
  simp only [Fin.sum_univ_four,exponent,bucket,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  dsimp [nonstarPrice,A,γ,N]
  norm_num
  ring

end Sarkozy.RecordInduction.MiddleRoot.L10
