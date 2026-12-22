module

public import Supplement.PhysicalSelectedMiddleMatchingPairCap
public import Sarkozy.DensityUpgrade.StrongF

/-! The two-endpoint variance inequality for the averaged matching-pair frame
on the actual reserved half laws. Either endpoint projection may be removed
before applying its published frame cap. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.OpsFeature Sarkozy.Mixing Sarkozy.ClassData Sarkozy.EnvelopeSteps

private theorem coord_expectation (b : Blk) (i : Fin 3) (f : Label b → ℝ) :
    E b (fun x=>f (coord b i x))=base b f := by
  let P (k) (t : ZMod (primes b k)×ZMod (primes b k)×ZMod (primes b k)) := ![t.1,t.2.1,t.2.2] i
  have hfo (k) : (3:ℝ)≤Fintype.card (ZMod (primes b k)) := by
    rw [ZMod.card]
    exact_mod_cast (show 3≤primes b k by have := physical_prime_floor b k;omega)
  have hsite k u : (∑ z,if P k z=u then wE z else 0) = 1/(Fintype.card (ZMod (primes b k)):ℝ) := by
    fin_cases i
    · exact fiberE0 (hfo _) _
    · exact fiberE1 (hfo _) _
    · exact fiberE2 (hfo _) _
  have h := sum_prod_single (fun k (z : ZMod (primes b k)×ZMod (primes b k)×ZMod (primes b k))=>wE z) P f
  simp_rw [hsite] at h
  exact h

theorem physical_chart_marginal (w : Target.Weil) (b : Blk) (s : Bool) (i : Fin 3) (f : Label b→ℝ) :
    halfE w b (orientation s) (fun z=>f (chartRead b s i z))=base b f := by
  rw [chart_expectation]
  simp_rw [chart_read_place]
  exact coord_expectation b i f

noncomputable def synth {b c : Blk} (s t : Bool) (f : Fin 3→Fin 3→Label b→Label c→ℝ)
    (x : Half b) (y : Half c) : ℝ :=
  ∑ i,∑ j,Real.sqrt (chamberWeight s t i j:ℝ)*f i j (chartRead b s i x) (chartRead c t j y)

noncomputable def pairE (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) : ℝ :=
  halfE w b (orientation s) (fun x=>halfE w c (orientation t) (F x))

noncomputable def featureEnergy (w : Target.Weil) {b c : Blk} (s t : Bool)
    (f : Fin 3→Fin 3→Label b→Label c→ℝ) : ℝ :=
  ∑i,∑j,pairE w s t (fun x y=>f i j (chartRead b s i x) (chartRead c t j y)^2)

private theorem synth_left (w : Target.Weil) {b c : Blk} (s t : Bool)
    (f : Fin 3→Fin 3→Label b→Label c→ℝ) (hl : ∀ i j v,base b (fun u=>f i j u v)=0) (y : Half c) :
    halfE w b (orientation s) (fun x=>synth s t f x y)=0 := by
  rw [chart_expectation]
  have hz i j : E b (fun x=>f i j (coord b i x) (chartRead c t j y))=0 :=
    (coord_expectation b i (fun u=>f i j u (chartRead c t j y))).trans (hl i j _)
  simp only [synth,chart_read_place,E_sum,E_mul,hz,mul_zero,sum_const_zero]

private theorem synth_right (w : Target.Weil) {b c : Blk} (s t : Bool)
    (f : Fin 3→Fin 3→Label b→Label c→ℝ) (hr : ∀ i j u,base c (f i j u)=0) (x : Half b) :
    halfE w c (orientation t) (synth s t f x)=0 := by
  rw [chart_expectation]
  simp only [synth,chart_read_place,E_sum,E_mul,coord_expectation,hr,mul_zero,sum_const_zero]

private theorem pair_sub (w : Target.Weil) {b c : Blk} (s t : Bool) (A B : Half b→Half c→ℝ) :
    pairE w s t (fun x y=>A x y-B x y)=pairE w s t A-pairE w s t B := by
  simp only [pairE,halfE,mul_sub,sum_sub_distrib]

private theorem pair_comm (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    pairE w s t F=pairE w t s (fun y x=>F x y) := by
  unfold pairE
  simp_rw [chart_expectation]
  exact E_comm b c _

private theorem half_mul (w : Target.Weil) (b : Blk) (s : Bool) (a : ℝ) (f : Half b→ℝ) :
    halfE w b (orientation s) (fun x=>a*f x)=a*halfE w b (orientation s) f := by
  simp_rw [chart_expectation]
  exact E_mul b a _

private theorem pair_nonneg (w : Target.Weil) {b c : Blk} (s t : Bool) {F : Half b→Half c→ℝ}
    (h : ∀ x y,0≤F x y) : 0≤pairE w s t F := by
  unfold pairE
  simp_rw [chart_expectation]
  exact E_nonneg b fun x=>E_nonneg c fun y=>h _ _

private theorem pair_as_sum (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    pairE w s t F=∑z : Triple b×Triple c,(mEB z.1*mEB z.2)*F (chartPlace b s z.1) (chartPlace c t z.2) := by
  unfold pairE
  simp_rw [chart_expectation]
  simp only [E,mul_sum,Fintype.sum_prod_type,mul_assoc]

private theorem pair_cs (w : Target.Weil) {b c : Blk} (s t : Bool) (A B : Half b→Half c→ℝ) :
    pairE w s t (fun x y=>A x y*B x y)^2 ≤ pairE w s t (fun x y=>A x y^2)*pairE w s t (fun x y=>B x y^2) := by
  simp_rw [pair_as_sum]
  exact Sarkozy.DensityUpgrade.strongF_weighted_cs (fun z : Triple b×Triple c=>mEB z.1*mEB z.2)
    (fun z=>mul_nonneg (nonneg_density b z.1) (nonneg_density c z.2)) (fun z=>A _ _) (fun z=>B _ _)

/-- The physical synthesis pairs to zero with every one-endpoint function. -/
theorem physical_pair_orthogonal (w : Target.Weil) {b c : Blk} (s t : Bool)
    (f : Fin 3→Fin 3→Label b→Label c→ℝ) (hl : ∀ i j v, base b (fun u=>f i j u v)=0)
    (hr : ∀ i j u, base c (f i j u)=0) (F : Half b→Half c→ℝ) (A : Half b→ℝ) (B : Half c→ℝ) :
    pairE w s t (fun x y=>F x y*synth s t f x y) =
    pairE w s t (fun x y=>(F x y-A x-B y)*synth s t f x y) := by
  have ha : pairE w s t (fun x y=>A x*synth s t f x y)=0 := by
    unfold pairE
    simp_rw [half_mul,synth_right w s t f hr,mul_zero]
    simp only [halfE,mul_zero,sum_const_zero]
  have hb : pairE w s t (fun x y=>B y*synth s t f x y)=0 := by
    rw [pair_comm]
    unfold pairE
    simp_rw [half_mul,synth_left w s t f hl,mul_zero]
    simp only [halfE,mul_zero,sum_const_zero]
  simp_rw [sub_mul,pair_sub,ha,hb,sub_zero]

/-- Dual form of the physical matching-pair cap with both one-site variances
reserved. In particular the endpoint projections may be the two actual
conditional half expectations of the same exterior test. -/
theorem physical_pair_variance (w : Target.Weil) {b c : Blk} (s t : Bool)
    (f : Fin 3→Fin 3→Label b→Label c→ℝ) (hl : ∀ i j v, base b (fun u=>f i j u v)=0)
    (hr : ∀ i j u, base c (f i j u)=0) (F : Half b→Half c→ℝ) (A : Half b→ℝ) (B : Half c→ℝ) :
    pairE w s t (fun x y=>F x y*synth s t f x y)^2 ≤
      (capQ (classIndex s t):ℝ)*pairE w s t (fun x y=>(F x y-A x-B y)^2)*featureEnergy w s t f := by
  rw [physical_pair_orthogonal w s t f hl hr F A B]
  have h := pair_cs w s t (fun x y=>F x y-A x-B y) (synth s t f)
  have hg : pairE w s t (fun x y=>synth s t f x y^2) ≤ (capQ (classIndex s t):ℝ)*featureEnergy w s t f :=
    physical_pair_cap w b c s t f hl hr
  exact h.trans ((mul_le_mul_of_nonneg_left hg (pair_nonneg w s t fun x y=>sq_nonneg _)).trans_eq (by ring))

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
