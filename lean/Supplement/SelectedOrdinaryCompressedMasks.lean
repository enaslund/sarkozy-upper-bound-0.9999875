module

public import Supplement.SelectedOrdinaryCompressedTally
public import Sarkozy.F3Kernel.BitSets

/-! Twelve-site physical edge sets as 144-bit natural numbers.
Column-major bit positions agree with the first-edge order for every cylinder. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed.Bits
open Finset Sarkozy.Extraction Sarkozy.ExtractionK

def full : ℕ := 2^144-1
def neg (n : ℕ) : ℕ := full ^^^ n
def cell (e : Edge) : ℕ := 2^rank e
def before (e : Edge) : ℕ := 2^rank e-1
def row (i : I) : ℕ := 5445847423328601499764522166702896582657 <<< i.val
def col (j : I) : ℕ := 4095 <<< (12*j.val)
def cross (d : Bool) : ℕ := if d then 4264099353374145273572389540038306809564940 else 1110952824695629808250828059609413023105840
def Hit (m : ℕ) (g : Edge) : Prop := m.testBit (rank g)=true
instance (m : ℕ) (g : Edge) : Decidable (Hit m g) := inferInstanceAs (Decidable (m.testBit _=true))

theorem rank_lt (e : Edge) : rank e<144 := by unfold rank;omega
theorem cross_lt : ∀d,cross d<2^144 := by decide +kernel

theorem hit_neg (m : ℕ) (g : Edge) : Hit (neg m) g ↔ ¬Hit m g := by
  simp only [Hit,neg,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (rank_lt g)]
  cases m.testBit (rank g) <;> decide
theorem hit_and (m n : ℕ) (g : Edge) : Hit (m&&&n) g ↔ Hit m g ∧ Hit n g := by simp [Hit]
theorem hit_or (m n : ℕ) (g : Edge) : Hit (m|||n) g ↔ Hit m g ∨ Hit n g := by simp [Hit]
theorem hit_cell (e g : Edge) : Hit (cell e) g ↔ g=e := by simp [Hit,cell,Nat.testBit_two_pow,rank_inj.eq_iff,eq_comm]
theorem hit_before (e g : Edge) : Hit (before e) g ↔ rank g<rank e := by simp [Hit,before]
theorem hit_row : ∀i g,Hit (row i) g ↔ g.1=i := by decide +kernel
theorem hit_col : ∀j g,Hit (col j) g ↔ g.2=j := by decide +kernel
theorem hit_cross : ∀d g,Hit (cross d) g ↔ g∈physical d := by decide +kernel
theorem hit_zero (g : Edge) : ¬Hit 0 g := by simp [Hit]

def connectors (e f : Edge) : ℕ := cell (e.1,f.2) ||| cell (f.1,e.2)
def flags (e f : Edge) (m : Bool×Bool) : ℕ :=
  (if m.1 then cell (e.1,f.2) else 0) ||| (if m.2 then cell (f.1,e.2) else 0)
def star (e : Edge) : ℕ := row e.1 ||| col e.2
def present (d : Bool) : Code→ℕ
  | (e,.inl (f,m)) => cell e ||| cell f ||| (cross d &&& flags e f m)
  | (e,.inr (k,j)) => cell e ||| cell (e.1,k) ||| cell (j,e.2)
def absent (d : Bool) : Code→ℕ
  | (e,.inl (f,m)) => cross d &&& (before e ||| (neg (star e) &&& before f) |||
                        (connectors e f &&& neg (flags e f m)))
  | (e,.inr (k,j)) => cross d &&& (before e ||| (row e.1 &&& neg (cell e) &&& before (e.1,k)) |||
                        (col e.2 &&& neg (cell e) &&& before (j,e.2)) ||| neg (star e))
def avail (d : Bool) (c : Code) : ℕ := cross d &&& neg (present d c ||| absent d c)

theorem hit_flags (e f g : Edge) (m : Bool×Bool) : Hit (flags e f m) g ↔ g∈bits e f m := by
  rcases m with ⟨a,b⟩;cases a <;> cases b <;> simp [flags,bits,hit_or,hit_cell,hit_zero]
theorem hit_connectors (e f g : Edge) : Hit (connectors e f) g ↔ g=(e.1,f.2) ∨ g=(f.1,e.2) := by
  simp only [connectors,hit_or,hit_cell]
theorem hit_star (e g : Edge) : ¬Hit (star e) g ↔ PairDisj e g := by simp [star,hit_or,hit_row,hit_col,PairDisj,ne_comm]

theorem hit_P (d : Bool) (c : Code) (g : Edge) : Hit (present d c) g ↔ g∈(cert (physical d) c).1 := by
  rcases c with ⟨e,⟨f,m⟩|⟨k,j⟩⟩
  · simp only [present,hit_or,hit_cell,hit_and,hit_cross,hit_flags,cert,datumA,mem_union,mem_insert,mem_singleton,mem_inter,con,mem_filter]
    have h (h : g∈bits e f m) : g=(e.1,f.2) ∨ g=(f.1,e.2) := by
      rcases m with ⟨a,b⟩;cases a <;> cases b <;> simp [bits] at h <;> tauto
    tauto
  · simp only [present,hit_or,hit_cell,cert,datumB,mem_insert,mem_singleton];tauto

theorem hit_A (d : Bool) (c : Code) (g : Edge) : Hit (absent d c) g ↔ g∈(cert (physical d) c).2 := by
  rcases c with ⟨e,⟨f,m⟩|⟨k,j⟩⟩
  · simp only [absent,hit_and,hit_or,hit_cross,hit_before,hit_neg,hit_star,hit_flags,hit_connectors,cert,datumA,mem_union,mem_filter,mem_sdiff,con]
    tauto
  · simp only [absent,hit_and,hit_or,hit_cross,hit_before,hit_neg,hit_star,hit_row,hit_col,hit_cell,
      cert,datumB,mem_union,mem_filter,rowArms,colArms]
    tauto

theorem hit_free (d : Bool) (c : Code) (g : Edge) : Hit (avail d c) g ↔ g∈free (physical d) c := by
  simp only [avail,hit_and,hit_cross,hit_neg,hit_or,hit_P,hit_A,free,mem_sdiff,mem_union]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed.Bits
