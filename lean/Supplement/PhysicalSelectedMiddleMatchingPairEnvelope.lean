module

public import Supplement.PhysicalSelectedMiddleMatchingPairAnalysis

/-! The positive, chamber-averaged EE envelope of the published witness, with
the class cap and the constant-fibre reserve on its actual marked pair. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.OpsFeature Sarkozy.Mixing Sarkozy.ClassData

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- Quadratic form of `V D V*` for the specified common six-chamber EE witness.
The adjoints here are computed on the actual half marginals. -/
noncomputable def envelope (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) : ℝ :=
  ∑ i,∑ j,(chamberWeight s t i j:ℝ)*labelsE b c (fun u v=>(adjoint w s t i j F u v)^2)

private theorem labels_nonneg (b c : Blk) {f : Label b→Label c→ℝ} (h : ∀u v,0≤f u v) : 0≤labelsE b c f := by
  simp only [labelsE,base_uniform]
  have hb : 0≤(size b)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hc : 0≤(size c)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  exact mul_nonneg hb (sum_nonneg fun u _=>mul_nonneg hc (sum_nonneg fun v _=>h u v))

theorem envelope_nonneg (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) : 0≤envelope w s t F :=
  sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (Rat.cast_nonneg.mpr (chamberWeight_nonneg s t i j))
    (labels_nonneg b c fun _ _=>sq_nonneg _)

/-- A two-parameter family of bounds, for arbitrary functions of each separate
endpoint. Taking either test constant gives the actual full mean-square reserve. -/
theorem physical_envelope_variance (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ)
    (A : Half b→ℝ) (B : Half c→ℝ) :
    envelope w s t F ≤ (capQ (classIndex s t):ℝ)*pairE w s t (fun x y=>(F x y-A x-B y)^2) := by
  let X := fun i j=>adjoint w s t i j F
  let W := fun i j=>(chamberWeight s t i j:ℝ)
  let f := fun i j u v=>Real.sqrt (W i j)*X i j u v
  have hW i j : 0≤W i j := Rat.cast_nonneg.mpr (chamberWeight_nonneg s t i j)
  have hl i j v : base b (fun u=>X i j u v)=0 := (adjoint_centered w s t i j F).1 v
  have hr i j u : base c (X i j u)=0 := (adjoint_centered w s t i j F).2 u
  have h1 : featureEnergy w s t f=envelope w s t F := by
    unfold featureEnergy envelope
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [labels_read w s t i j (fun u v=>f i j u v^2)]
    simp only [f,mul_pow,Real.sq_sqrt (hW i j),labels_mul,W,X]
  have h2 i j : pairE w s t (fun x y=>F x y*(Real.sqrt (W i j)*f i j (chartRead b s i x) (chartRead c t j y)))=
      W i j*labelsE b c (fun u v=>X i j u v^2) := by
    have ha := adjoint_replay w s t i j F (X i j) (hl i j) (hr i j)
    have e (z a : ℝ) : z*(Real.sqrt (W i j)*(Real.sqrt (W i j)*a))=W i j*(z*a) := by
      have hh := Real.mul_self_sqrt (hW i j)
      calc _ = (Real.sqrt (W i j)*Real.sqrt (W i j))*(z*a) := by ring
           _ = _ := by rw [hh]
    simp only [f,e,pair_mul]
    rw [←ha]
    simp only [X,pow_two]
  have he : pairE w s t (fun x y=>F x y*synth s t f x y)=envelope w s t F := by
    simp only [synth,mul_sum,pair_sum,envelope]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>h2 i j
  have h := physical_pair_variance w s t f (fun i j v=>by simp only [f,base_mul,hl,mul_zero])
    (fun i j u=>by simp only [f,base_mul,hr,mul_zero]) F A B
  rw [h1,he,pow_two] at h
  by_cases h0 : envelope w s t F=0
  · rw [h0]
    have hc : 0≤(capQ (classIndex s t):ℝ) := by
      cases s <;> cases t <;> norm_num [classIndex,capQ]
    apply mul_nonneg hc
    unfold pairE
    simp_rw [chart_expectation]
    exact E_nonneg b fun _=>E_nonneg c fun _=>sq_nonneg _
  · exact le_of_mul_le_mul_right h ((envelope_nonneg w s t F).lt_of_ne' h0)

private theorem base_const (b : Blk) (a : ℝ) : base b (fun _=>a)=a := by
  rw [base_uniform]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change (size b)⁻¹*(size b*a)=a
  rw [←mul_assoc,inv_mul_cancel₀ (by unfold size;exact_mod_cast Fintype.card_ne_zero),one_mul]

private theorem pair_const (w : Target.Weil) {b c : Blk} (s t : Bool) (a : ℝ) :
    pairE w s t (fun (_ : Half b) (_ : Half c)=>a)=a := by
  rw [labels_read w s t 0 0 (fun (_ : Label b) (_ : Label c)=>a)]
  simp only [labelsE,base_const]

private theorem pair_minus (w : Target.Weil) {b c : Blk} (s t : Bool) (F G : Half b→Half c→ℝ) :
    pairE w s t (fun x y=>F x y-G x y)=pairE w s t F-pairE w s t G := by
  simp only [pairE,halfE,mul_sub,sum_sub_distrib]

/-- Independent copies of the two genuine matching halves, as in the product
of the constant-fibre projectors on the marked blocks. -/
noncomputable def independent (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :=
  pairE w s t (fun x y=>pairE w s t (fun x' y'=>F x y*F x' y'))

theorem independent_eq (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    independent w s t F = pairE w s t F^2 := by
  simp only [independent,pair_mul]
  simp_rw [mul_comm _ (pairE w s t F),pair_mul,pow_two]

/-- On the actual old matching pair, the positive averaged envelope and its
own cap times the independent-halves energy fit below the same cap times the
full oriented diagonal. This is the local variance subtraction of §23. -/
theorem physical_envelope_mean_reserve (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    envelope w s t F+(capQ (classIndex s t):ℝ)*independent w s t F ≤
      (capQ (classIndex s t):ℝ)*pairE w s t (fun x y=>F x y^2) := by
  let m := pairE w s t F
  have h := physical_envelope_variance w s t F (fun _=>m) (fun _=>0)
  have e (a : ℝ) : (a-m-0)^2=(a^2-2*m*a)-(-(m^2)) := by ring
  simp_rw [e,pair_minus,pair_mul,pair_const] at h
  rw [independent_eq]
  change envelope w s t F+_*m^2≤_
  change envelope w s t F≤_*(pairE w s t (fun x y=>F x y^2)-2*m*m-(-(m^2))) at h
  linarith only [h]

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
