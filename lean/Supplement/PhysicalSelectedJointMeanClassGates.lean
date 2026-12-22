module

public import Supplement.PhysicalSelectedJointMeanCoefficients

/-! The per-word comparison gates for the actual mixed and pure-degree
middle allocations, before merging opposite matching orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.ClassData Sarkozy.Allocation

def etaMeanQ (pure : Bool) (n : ℕ) : ℚ := if pure ∧ n≤10 then etaQ n else eta0
def zetaMeanQ (pure : Bool) (n : ℕ) : ℚ := if pure ∧ n≤9 then zetaQ n else zeta0
def rhoMeanQ (pure : Bool) (n : ℕ) : ℚ := if pure ∧ n≤10 then rhoQ^n else 1

def matchingWordCostQ (aligned : Bool) := if aligned then wQ 12 else wQ 13

/-- Includes the full conservative variance reservation on each pure quadratic
or quartic word, before averaging the class. -/
def pureFoldCostQ (k : ℕ) : ℚ := (1-(if k=2 ∨ k=4 then 1/4 else 0))*foldCapQ k

private theorem finite_matching : ∀ n : Fin 11,2≤n.val → ∀ p a : Bool,
    0≤etaMeanQ p n ∧ etaMeanQ p n≤63*matchingWordCostQ a := by decide +kernel

private theorem finite_odd : ∀ t : Fin 3,∀ n : Fin 10,1≤n.val → ∀ p : Bool,
    0 ≤ sigmaQ^(2*t.val+1)*zetaMeanQ p n ∧ sigmaQ^(2*t.val+1)*zetaMeanQ p n≤63/4 := by decide +kernel

private theorem finite_even : ∀ t : Fin 3,∀ n : Fin 12,∀ p : Bool,
    0 ≤ sigmaQ^(2*t.val+2)*rhoMeanQ p n ∧
      (if t.val=0 then 4/hStar^2 else 0)+sigmaQ^(2*t.val+2)*rhoMeanQ p n≤63*pureFoldCostQ (2*t.val+2) := by decide +kernel

theorem actual_matching_word_gate {n : ℕ} (hn : 2≤n) (pure aligned : Bool) :
    0≤etaMeanQ pure n ∧ etaMeanQ pure n≤63*matchingWordCostQ aligned := by
  by_cases h : n≤10
  · exact finite_matching ⟨n,by omega⟩ hn pure aligned
  · simpa only [etaMeanQ,h,and_false,ite_false,Bool.false_eq_true,false_and] using finite_matching ⟨2,by decide⟩ (by decide) false aligned

theorem actual_odd_word_gate {k n : ℕ} (hk : k=1 ∨ k=3 ∨ k=5) (hn : 1≤n) (pure : Bool) :
    0 ≤ sigmaQ^k*zetaMeanQ pure n ∧ sigmaQ^k*zetaMeanQ pure n≤63/4 := by
  obtain ⟨t,ht⟩ : ∃ t : Fin 3,k=2*t.val+1 := by
    rcases hk with rfl|rfl|rfl <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
  rw [ht]
  by_cases h : n≤9
  · exact finite_odd t ⟨n,by omega⟩ hn pure
  · simpa only [zetaMeanQ,h,and_false,ite_false,Bool.false_eq_true,false_and] using finite_odd t ⟨1,by decide⟩ (by decide) false

theorem actual_even_word_gate {k : ℕ} (hk : k=2 ∨ k=4 ∨ k=6) (n : ℕ) (pure : Bool) :
    0 ≤ sigmaQ^k*rhoMeanQ pure n ∧
      (if k=2 then 4/hStar^2 else 0)+sigmaQ^k*rhoMeanQ pure n≤63*pureFoldCostQ k := by
  obtain ⟨t,ht⟩ : ∃ t : Fin 3,k=2*t.val+2 := by
    rcases hk with rfl|rfl|rfl <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
  have e : k=2 ↔ t.val=0 := by omega
  rw [show (if k=2 then 4/hStar^2 else 0 : ℚ)=(if t.val=0 then 4/hStar^2 else 0) from if_congr e rfl rfl,ht]
  by_cases h : n≤10
  · exact finite_even t ⟨n,by omega⟩ pure
  · simpa only [rhoMeanQ,h,and_false,ite_false,Bool.false_eq_true,false_and] using finite_even t ⟨0,by decide⟩ false

/-- An ordered sum with a factor one half counts each marked pair once. -/
theorem secondSum_ordered {J : Type} [Fintype J] [DecidableEq J] (z : J → ℝ) :
    secondSum z=(∑ i,∑ j∈univ.erase i,z i*z j)/2 := by
  unfold secondSum firstSum
  have e (i : J) : (∑ j∈univ.erase i,z i*z j)=z i*(∑ j,z j)-z i^2 := by
    have h := sum_erase_add (s:=univ) (f:=fun j => z i*z j) (mem_univ i)
    rw [show (∑ x,z i*z x)=z i*(∑ x,z x) from (mul_sum ..).symm] at h
    rw [pow_two]
    linarith only [h]
  simp only [e,sum_sub_distrib,←sum_mul,pow_two]

/-- With the cap of its own orientation on each marked pair, the degree-two
piece of the physical coefficient lies below the reserved comparison charge. -/
theorem marked_matching_residual {J : Type} [Fintype J] [DecidableEq J] (z : J → ℝ) (hz : ∀ a,0≤z a)
    (j : J → Fin 2) (n : ℕ) (hn : 2≤n) (pure : Bool) :
    (etaMeanQ pure n:ℝ)*secondSum z ≤
      63*((∑ a,∑ b∈univ.erase a,(matchingWordCostQ (j a==j b):ℝ)*(z a*z b))/2) := by
  have hv (a b : J) := (Rat.cast_le (K:=ℝ)).mpr (actual_matching_word_gate hn pure (j a==j b)).2
  simp only [Rat.cast_mul,Rat.cast_ofNat] at hv
  have h := sum_le_sum (s:=(univ : Finset J)) fun a _ => sum_le_sum (s:=univ.erase a) fun b _ =>
    mul_le_mul_of_nonneg_right (hv a b) (mul_nonneg (hz a) (hz b))
  let S := ∑ a,∑ b∈univ.erase a,z a*z b
  let T := ∑ a,∑ b∈univ.erase a,(matchingWordCostQ (j a==j b):ℝ)*(z a*z b)
  have e₁ : (etaMeanQ pure n:ℝ)*S=∑ a,∑ b∈univ.erase a,(etaMeanQ pure n:ℝ)*(z a*z b) := by
    unfold S
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_sum ..
  have e₂ : 63*T=∑ a,∑ b∈univ.erase a,(63*(matchingWordCostQ (j a==j b):ℝ))*(z a*z b) := by
    unfold T
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
  have H : (etaMeanQ pure n:ℝ)*S≤63*T := e₁.trans_le (h.trans_eq e₂.symm)
  rw [secondSum_ordered]
  change (etaMeanQ pure n:ℝ)*(S/2)≤63*(T/2)
  linarith only [H]

end Sarkozy.RecordInduction.Selected.Repair
