module

public import Sarkozy.Spectral.LocalVariance
public import Supplement.SelectedUpperRootHistoricalDegreeVariance

/-! Expose the conditions imposed by a new vertex one neighbour at a time.
With a uniform host labelling in each fibre, the fibre characteristic
function has a small mean square in the exposed field element. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Spectral

variable {A Y : Type*} [Fintype A] [Fintype Y]

/-- For one more prescribed sign, the earlier signs cost the square root of
their probability by Cauchy–Schwarz over the remaining coordinates. -/
theorem step (μ : FiniteLaw A) (ν : FiniteLaw Y) (s s' : A→ℝ)
    (g q q' : A→Y→ℝ) {ε : ℝ} (hε : 0≤ε) (t : ℕ)
    (hs : ∀ a, s a=ν.expect (fun y=>g a y*q a y))
    (hs' : ∀ a, s' a=ν.expect (fun y=>g a y*q' a y))
    (hg : ∀ a y,g a y=0 ∨ g a y=1)
    (hq : ∀ a y, 100/101 ≤ q a y)
    (hprob : ∀ a y,g a y≠0→q' a y≤5/8*q a y)
    (hpaley : ∀ y, μ.expect (fun a=>(2*q' a y-q a y)^2)≤ε^2)
    (ht : ∀ a,s a≤(5/8)^t) :
    (∀ a,s' a≤(5/8)^(t+1)) ∧
      l2 μ (fun a=>2^(t+1)*s' a-2^t*s a)≤(11/10)*(8/5)^t*ε := by
  have hgs (a) : ν.expect (g a)≤(101/100)*(5/8)^t := by
    have h := ν.expect_mono (f:=g a) (g:=fun y=>(101/100)*(g a y*q a y)) (fun y=>by
      rcases hg a y with h|h
      · rw [h]; norm_num
      · rw [h,one_mul]; linarith only [hq a y])
    rw [FiniteLaw.expect_const_mul,←hs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ht a) (by norm_num))
  have hdiff (a) : 2*s' a-s a=ν.expect (fun y=>g a y*(2*q' a y-q a y)) := by
    rw [hs,hs',←FiniteLaw.expect_const_mul,←FiniteLaw.expect_sub]
    exact ν.expect_congr fun y=>by ring
  have hcs (a) : (2*s' a-s a)^2≤((101/100)*(5/8)^t)*ν.expect (fun y=>(2*q' a y-q a y)^2) := by
    rw [hdiff]
    have h1 := ν.cauchy_schwarz_sq (g a) (fun y=>2*q' a y-q a y)
    have he : ν.expect (fun y=>(g a y)^2)=ν.expect (g a) := ν.expect_congr fun y=>by
      rcases hg a y with h|h <;> rw [h] <;> norm_num
    rw [he] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hgs a) (ν.second_moment_nonneg _))
  constructor
  · intro a
    rw [hs',pow_succ,mul_comm]
    have h := ν.expect_mono (f:=fun y=>g a y*q' a y) (g:=fun y=>5/8*(g a y*q a y)) (fun y=>by
      rcases hg a y with h|h
      · rw [h]; ring_nf; rfl
      · simpa only [h,one_mul] using hprob a y (by rw [h]; exact one_ne_zero))
    rw [FiniteLaw.expect_const_mul,←hs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ht a) (by norm_num))
  · have he := μ.expect_mono hcs
    rw [FiniteLaw.expect_const_mul,Spectral.expect_comm] at he
    have hi := ν.expect_le_const hpaley
    have he' := he.trans (mul_le_mul_of_nonneg_left hi (by positivity))
    have hscale (a) : 2^(t+1)*s' a-2^t*s a=2^t*(2*s' a-s a) := by rw [pow_succ]; ring
    have e : (fun a=>(2^(t+1)*s' a-2^t*s a)^2) = fun a=>((2:ℝ)^2)^t*(2*s' a-s a)^2 := by
      funext a; rw [hscale,mul_pow,pow_right_comm]
    have h4 : ((2:ℝ)^2)^t*((101/100)*(5/8)^t) ≤ ((11/10)^2)*(((8/5)^2)^t) := by
      calc _ = (101/100)*((2^2)*(5/8):ℝ)^t := by rw [mul_pow]; ring
           _ ≤ _ := mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
    have hsq := mul_le_mul_of_nonneg_left he' (pow_nonneg (sq_nonneg (2:ℝ)) t)
    have target : l2 μ (fun a=>2^(t+1)*s' a-2^t*s a)^2 ≤ ((11/10)*(8/5)^t*ε)^2 := by
      rw [l2_sq,e,FiniteLaw.expect_const_mul]
      apply hsq.trans
      simpa only [mul_pow,pow_right_comm (8/5:ℝ) t 2,mul_assoc] using mul_le_mul_of_nonneg_right h4 (sq_nonneg ε)
    exact (abs_le_of_sq_le_sq' target (by positivity)).2

/-- Accumulate the ten one-sign increments in the physical probability
space of the new vertex. -/
theorem telescope (μ : FiniteLaw A) (s : ℕ→A→ℝ) {base ε : ℝ} (n : ℕ)
    (h0 : l2 μ (fun a=>s 0 a-1)≤base)
    (hstep : ∀ t<n, l2 μ (fun a=>2^(t+1)*s (t+1) a-2^t*s t a)≤(11/10)*(8/5)^t*ε) :
    l2 μ (fun a=>2^n*s n a-1)≤base + ∑ t∈range n,(11/10)*(8/5)^t*ε := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h := ih (fun t ht=>hstep t (by omega))
    have he (a) : 2^(n+1)*s (n+1) a-1 = (2^n*s n a-1)+(2^(n+1)*s (n+1) a-2^n*s n a) := by ring
    simp_rw [he]
    apply (l2_add_le μ _ _).trans
    rw [sum_range_succ,←add_assoc]
    exact add_le_add h (hstep n (by omega))

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
