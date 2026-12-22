module

public import Supplement.SelectedOrdinaryCompressedFactors

/-! Exact two-vertex kernel prices and a rounded integer majorant for the
number of free edges meeting the witness rectangle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.JointRows
variable {p : ℕ} [Fact p.Prime]

def cyc (P : Finset Edge) (w : Fin 2→Edge) : ℕ :=
  if ((w 0).1,(w 1).2)∈P ∧ ((w 1).1,(w 0).2)∈P then 2 else 1

theorem acyclic_two {K : Finset (Fin 2×Fin 2)} (h : ¬((0,1)∈K ∧ (1,0)∈K)) : IsAcyclicWitness K := by
  let n (i : Fin 2) : ℕ := if (0,1)∈K then i.val else 1-i.val
  have step {i j : Fin 2} (a : WitnessArc K i j) : n i<n j := by
    rcases a with ⟨m,ne⟩
    fin_cases i <;> fin_cases j <;> simp_all [n]
  have path {i j : Fin 2} (a : Relation.TransGen (WitnessArc K) i j) : n i<n j := by
    induction a with
    | single h => exact step h
    | tail a h ih => exact lt_trans ih (step h)
  exact fun i h=>lt_irrefl _ (path h)

theorem rect {X P A : Finset Edge} {w : Fin 2→Edge} (hw : IsWitness X P A w)
    (odd : p≠2) (h4 : FourCycleBound p) (s : I→I→ℤ) (pm : ∀e∈P,s e.1 e.2=1 ∨ s e.1 e.2= -1) :
    Influence.OpBound (injTuples (ZMod p) (witV w)) (injTuples (ZMod p) (witW w))
      (rectKer s P (witV w) (witW w)) ((cyc P w:ℝ)*√(p:ℝ)^2) := by
  let K := witnessIdx P w
  unfold cyc
  split
  next yes =>
    have q := IsWitness.rectKer_opBound_twoCycles hw odd h4 s pm (cmp_component_card_le_two K)
    apply q.mono (by positivity)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (cmp_twoCycleCount_le_one K)).trans_eq (by norm_num)
  next no =>
    have h : ¬((0,1)∈K ∧ (1,0)∈K) := fun ⟨a,b⟩=>no ⟨mem_witnessIdx.mp a,mem_witnessIdx.mp b⟩
    simpa only [Nat.cast_one,one_mul,witV,witW] using IsWitness.rectKer_opBound_acyclic hw odd s pm (acyclic_two h)

def free (X : Finset Edge) (c : Code) := X\((cert X c).1∪(cert X c).2)
def excess (X : Finset Edge) (c : Code) : ℕ :=
  ((free X c).filter (fun e=>e.1∈witV (wit c))).card+((free X c).filter (fun e=>e.2∈witW (wit c))).card
def rounded (n : ℕ) : ℕ := (10000*2^n).sqrt+1
def fee (X : Finset Edge) (c : Code) : ℕ :=
  cyc (cert X c).1 (wit c)*rounded (excess X c)

theorem rounded_ge (n : ℕ) : 100*Real.sqrt ((2:ℝ)^n)≤(rounded n:ℝ) := by
  have h : 10000*(2:ℝ)^n ≤(rounded n:ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' (10000*2^n)).le
  have a := Real.sq_sqrt (by positivity : 0≤(2:ℝ)^n)
  have b : 0≤(rounded n:ℝ) := Nat.cast_nonneg _
  nlinarith only [h,a,b,Real.sqrt_nonneg ((2:ℝ)^n),sq_nonneg ((rounded n:ℝ)-100*Real.sqrt (2^n))]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
