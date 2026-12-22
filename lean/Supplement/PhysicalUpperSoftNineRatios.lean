module

public import Supplement.PhysicalUpperSoftNinePinnedRows
public import Supplement.PhysicalUpperSoftNineNormalized

/-! Pointwise comparison of each physical old and softened marginal with its
one-layer graph law. The price uses the actual graded insertion costs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.Extraction Sarkozy.UpperComparison
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

private theorem exp_payment (t : ℝ) : Real.exp t*(1-t)≤1 := by
  have e : 1-t≤Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
  exact (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add]; simp)

private theorem normalize_row {a b e M z r : ℝ} (a1 : a<1) (b1 : b<1) (e1 : e<1)
    (M0 : 1-b≤M) (M1 : M≤Real.exp b) (z0 : 1-e≤z) (z1 : z≤1+e) (r0 : 1-a≤M*r) (r1 : M*r≤Real.exp a) :
    let den := (1-a)*(1-b)*(1-e)
    den ≤ r/z ∧ r/z ≤ den⁻¹ := by
  have pa : 0<1-a := sub_pos.mpr a1
  have pb : 0<1-b := sub_pos.mpr b1
  have pe : 0<1-e := sub_pos.mpr e1
  have pq := mul_pos pa pb
  have pd := mul_pos pq pe
  have pz := pe.trans_le z0
  have pm := pb.trans_le M0
  have pr : 0≤r := nonneg_of_mul_nonneg_right (pa.le.trans r0) pm
  have m := (mul_le_mul_of_nonneg_right M1 pb.le).trans (exp_payment b)
  have za : z*(1-e)≤1 := (mul_le_mul_of_nonneg_right z1 pe.le).trans (by nlinarith only [sq_nonneg e])
  have lo : (1-a)*(1-b)≤r := by
    nlinarith only [mul_le_mul_of_nonneg_right r0 pb.le,mul_le_mul_of_nonneg_right m pr]
  have hi : r*((1-a)*(1-b))≤1 := by
    have v := (mul_le_mul_of_nonneg_right M0 pr).trans r1
    nlinarith only [mul_le_mul_of_nonneg_right v pa.le,exp_payment a]
  constructor
  · apply (le_div_iff₀ pz).mpr
    nlinarith only [mul_le_mul_of_nonneg_left za pq.le,lo]
  · rw [←one_div,div_le_div_iff₀ pz pd,one_mul]
    calc _ = (r*((1-a)*(1-b)))*(1-e) := by ring
         _ ≤ 1*(1-e) := mul_le_mul_of_nonneg_right hi pe.le
         _ ≤ z := by simpa only [one_mul] using z0

theorem budget_eq (c : ℕ × ℕ) : budget p c=(c.1:ℝ)*rp p+c.2*(p:ℝ)⁻¹ := by
  have pos : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have sq := Real.sq_sqrt pos.le
  have sr := Real.sqrt_pos.mpr pos
  unfold budget rp
  field_simp
  nlinarith only [congrArg (fun x : ℝ => (c.1:ℝ)*x) sq]

private theorem small_budget (hp : 2^47≤p) (c : ℕ × ℕ) (cap : c.1≤60 ∧ c.2≤1201) : budget p c<1 := by
  rw [budget_eq]
  have r := Frame.radius hp
  have q := pow_le_pow_left₀ r.1 r.2 2
  rw [Sarkozy.SpectralD.rp_sq] at q
  have ax : (c.1:ℝ)≤60 := by exact_mod_cast cap.1
  have bx : (c.2:ℝ)≤1201 := by exact_mod_cast cap.2
  linarith only [mul_le_mul ax r.2 r.1 (by norm_num),mul_le_mul bx q (by positivity) (by norm_num)]

noncomputable def marginalFloor (p : ℕ) (k : Fin 3) (c : ℕ × ℕ) (prices : ℚ × ℚ × ℚ) (n : ℕ) : ℝ :=
  (1-budget p c)*(1-budget p (halfCap k))*(1-massError p prices n)

def PointwiseRows (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (D : Coeff) (d : ℝ) : Prop :=
  0<d ∧ ∀ x ∈ injLabellings (ZMod p) (halfGraph k),∀ flip : Bool,
    let H := channelH (p:=p) D
    let z := kmass (halfLaw hn) H
    let row := (halfLaw hn).expect (fun y => (if flip=true then H y x else H x y)/z)
    d≤row ∧ row≤d⁻¹

theorem physical_pointwise_rows (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) :
    PointwiseRows hn (old k) (marginalFloor p k (oldCap k) (oldTraceTable k) (oldRestPrice k)) ∧
    PointwiseRows hn (new φ) (marginalFloor p k (newCap k) (newTraceTable k) (newRestPrice k)) := by
  have hm := physical_raw_moments hp h3 w h4 hn φ hc
  have rows := physical_row_intervals w h3 hn φ hc
  have half := halfMass_price w h3 k
  have sb := small_budget hp (halfCap k) (by fin_cases k <;> decide +kernel)
  have each (D : Coeff) (c : ℕ × ℕ) (prices : ℚ × ℚ × ℚ) (n : ℕ) (r : RowInterval hn D c)
      (eq : RawMoments (halfLaw hn) D prices n) (a : budget p c<1) (e : massError p prices n≤1/500000) :
      PointwiseRows hn D (marginalFloor p k c prices n) := by
    have se : massError p prices n<1 := e.trans_lt (by norm_num)
    have mass := abs_le.mp eq.1
    refine ⟨mul_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr sb)) (sub_pos.mpr se),?_⟩
    intro x hx flip
    have v := r x hx flip
    change -(massError p prices n)≤kmass (halfLaw hn) (channelH D)-1 ∧ kmass (halfLaw hn) (channelH D)-1≤ massError p prices n at mass
    have answer := normalize_row (z:=kmass (halfLaw hn) (channelH D)) a sb se half.1 half.2 (by linarith only [mass.1]) (by linarith only [mass.2]) v.1 v.2
    dsimp only
    simp only [div_eq_mul_inv,FiniteLaw.expect_mul_const]
    exact answer
  exact ⟨each _ _ _ _ rows.1 hm.1 (small_budget hp _ (by fin_cases k <;> decide +kernel)) (channel_errors hp k false),
    each _ _ _ _ rows.2 hm.2 (small_budget hp _ (by fin_cases k <;> decide +kernel)) (channel_errors hp k true)⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
