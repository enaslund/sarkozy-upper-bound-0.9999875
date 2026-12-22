module

public import Sarkozy.NormBoundsPaper3.MatchPrime

/-! The actual one-prime matching skew is a signed Paley edge in each direction
on the two object coordinates, up to an explicit `5/(p√p)` remainder. The
expansion uses the physical `P3` matrix and its exact counting denominator. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.NormBoundsPaper3 Sarkozy.MiddleComparison Sarkozy.NormBoundsPaper2
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

abbrev Triple (p : ℕ) := (ZMod p×ZMod p)×ZMod p
noncomputable def volume (p : ℕ) : ℝ := (p:ℝ)*((p:ℝ)-1)*((p:ℝ)-2)
noncomputable def posPart (u v : Triple p→ℝ) : ℝ :=
  ∑a,∑b,red u a*red v b*(chC a b+chH a b)
noncomputable def collC (u v : Triple p→ℝ) : ℝ :=
  ∑a,∑b,red u a*red v b*(chC a b*z0 (b.2-a.1))
noncomputable def collD (u v : Triple p→ℝ) : ℝ :=
  ∑a,∑b,red u a*red v b*(chH a b*z0 (b.1-a.2))
noncomputable def lead (u v : Triple p→ℝ) := (1/(volume p)^2)*posPart u v

/-- Exact physical skew, with the two collision terms exhibited. -/
theorem raw_eq (hE : (eSet (F:=ZMod p)).Nonempty) (h3 : p%4=3) (u v : Triple p→ℝ) :
    chg1 (P3 hE) (P3 hE) (1/2) (-1/2) 0 u v=(1/Nk (p:=p))*(1/4)*(posPart u v-collC u v-collD u v) := by
  set U := red u
  set V := red v
  have hvu : v ⬝ᵥ (P3 hE *ᵥ u) = (1 / Nk (p := p)) * ∑ a, ∑ b, U a * g2 b a * V b := by
    rw [form_red, sum_comm]
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hX : chg1 (P3 hE) (P3 hE) (1 / 2) (-1 / 2) 0 u v = (1 / Nk (p := p)) * ((1 / 4) *
      (∑ a, ∑ b, U a * V b * (chC a b + chH a b) -
        ∑ a, ∑ b, U a * V b * (chC a b * z0 (b.2 - a.1)) -
        ∑ a, ∑ b, U a * V b * (chH a b * z0 (b.1 - a.2)))) := by
    unfold chg1
    rw [hvu, form_red]
    have pt : ∀ a b, U a * g2 a b * V b - U a * g2 b a * V b =
        (1 / 2) * (U a * V b * (chC a b + chH a b) - U a * V b * (chC a b * z0 (b.2 - a.1)) -
          U a * V b * (chH a b * z0 (b.1 - a.2))) := by
      intro a b
      have := g2_skew h3 a b
      have e : U a * g2 a b * V b - U a * g2 b a * V b = U a * V b * (g2 a b - g2 b a) := by ring
      rw [e, this]
      ring
    have hsum : ∑ a, ∑ b, U a * g2 a b * V b - ∑ a, ∑ b, U a * g2 b a * V b =
        (1 / 2) * (∑ a, ∑ b, U a * V b * (chC a b + chH a b) -
          ∑ a, ∑ b, U a * V b * (chC a b * z0 (b.2 - a.1)) -
          ∑ a, ∑ b, U a * V b * (chH a b * z0 (b.1 - a.2))) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun b _ => pt a b
    have : 1 / 2 * (1 / Nk (p := p) * ∑ a, ∑ b, U a * g2 a b * V b) +
        -1 / 2 * (1 / Nk (p := p) * ∑ a, ∑ b, U a * g2 b a * V b) -
        0 * (1 / Nk (p := p) * ∑ a, ∑ b, U a * g2 a b * V b) =
        (1 / Nk (p := p)) * ((1 / 2) * (∑ a, ∑ b, U a * g2 a b * V b -
          ∑ a, ∑ b, U a * g2 b a * V b)) := by ring
    rw [this, hsum]
    ring
  rw [hX]
  unfold posPart collC collD
  simp only [U,V,mul_assoc]

/-- On two independent genuine injective half triples the leading kernel is
exactly the sum of the two crossed one-coordinate characters. -/
theorem lead_character_form (u v : Triple p→ℝ) :
    lead u v=∑x,∑y,m3 p x*m3 p y*(u x*v y*(chC x.1 y.1+chH x.1 y.1)) := by
  have flat (g : Triple p→ℝ) : (∑x,g x)=∑a : ZMod p×ZMod p,∑c : ZMod p,g (a,c) := Fintype.sum_prod_type g
  simp only [flat,lead,posPart,red,Finset.sum_mul,Finset.mul_sum,m3]
  apply sum_congr rfl
  intro a _
  conv_lhs => arg 2; intro b; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  rw [one_div,←inv_pow]
  simp only [div_eq_mul_inv,volume]
  ring

private theorem coefficient {q R A B : ℝ} (hq : 16≤q) (hR : 0<R) (hA : A*R=1/(q^2-3*q+4))
    (hB : B*R=1/(q*(q-1))) :
    0≤A-B ∧ ((A-B)*(q*Real.sqrt q)+2*A*Real.sqrt q)*R≤5/(q*Real.sqrt q) := by
  let D := q^2-3*q+4
  change A*R=1/D at hA
  have hq0 : 0<q := by linarith
  have hq1 : 0<q-1 := by linarith
  have hd : 0<D := by dsimp [D];nlinarith [mul_nonneg (by linarith : 0≤q-3) hq0.le]
  have hqD : D≤q*(q-1) := by dsimp [D];nlinarith
  have habR : (A-B)*R=1/D-1/(q*(q-1)) := by rw [sub_mul,hA,hB]
  have hab : 0≤A-B := nonneg_of_mul_nonneg_left (habR.symm ▸ sub_nonneg.mpr (one_div_le_one_div_of_le hd hqD)) hR
  refine ⟨hab,?_⟩
  have hr : 0<Real.sqrt q := Real.sqrt_pos.mpr hq0
  have he : q*(1/D-1/(q*(q-1)))≤2/D := by
    field_simp [hd.ne',hq0.ne',hq1.ne']
    dsimp [D]
    nlinarith
  have hq2 : 4*q^2≤5*D := by
    dsimp [D]
    nlinarith only [mul_nonneg (by linarith : 0≤q-15) hq0.le]
  apply (le_div_iff₀ (mul_pos hq0 hr)).mpr
  calc _ = q^2*(q*(1/D-1/(q*(q-1)))+2*(1/D)) := by
         rw [←habR,←hA]
         have hh := Real.mul_self_sqrt hq0.le
         calc _ = q*(Real.sqrt q*Real.sqrt q)*(q*((A-B)*R)+2*(A*R)) := by ring
              _ = _ := by rw [hh];ring
       _ ≤ q^2*(2/D+2*(1/D)) := mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (sq_nonneg _)
       _ = 4*q^2/D := by ring
       _ ≤ 5 := (div_le_iff₀ hd).mpr hq2

private theorem raw_norm_scalars (hE : (eSet (F:=ZMod p)).Nonempty) (hp : 16≤p) (h3 : p%4=3) :
    let M := volume p
    let R := ((p:ℝ)-2)*M
    let A := (1/Nk (p:=p))*(1/4)
    let B := 1/M^2
    0≤A-B ∧ ((A-B)*((p:ℝ)*Real.sqrt p)+2*A*Real.sqrt p)*R≤5/((p:ℝ)*Real.sqrt p) := by
  dsimp only
  have hp3 : 3≤p := by omega
  have hp' : (16:ℝ)≤p := by exact_mod_cast hp
  have h0 : (0:ℝ)<p := by linarith
  have h1 : (0:ℝ)<p-1 := by linarith
  have h2 : (0:ℝ)<p-2 := by linarith
  have hM : 0<volume p := M3_pos hp3
  apply coefficient hp' (mul_pos h2 hM)
  · simpa only [one_mul,mul_assoc,volume] using norm_const hE (by omega) h3 1
  · unfold volume
    field_simp [h0.ne',h1.ne',h2.ne']

/-- Strictly quantitative one-prime `N3` on the genuine printed matching
law. The normalized leading term has the displayed two character edges;
the hypotheses on the two tests are their actual `m3` centering. -/
theorem physical_prime_remainder (hE : (eSet (F:=ZMod p)).Nonempty) (hp : 16≤p) (h3 : p%4=3)
    (u v : Triple p→ℝ) (hu : ∑x,m3 p x*u x=0) (hv : ∑x,m3 p x*v x=0) :
    |chg1 (P3 hE) (P3 hE) (1/2) (-1/2) 0 u v-lead u v| ≤
      (5/((p:ℝ)*Real.sqrt p))*Real.sqrt (∑x,m3 p x*u x^2)*Real.sqrt (∑x,m3 p x*v x^2) := by
  let A : ℝ := (1/Nk (p:=p))*(1/4)
  let B : ℝ := 1/(volume p)^2
  let R : ℝ := ((p:ℝ)-2)*volume p
  let r := Real.sqrt (p:ℝ)
  let S := Real.sqrt (n2 (red u))*Real.sqrt (n2 (red v))
  let N := Real.sqrt (∑x,m3 p x*u x^2)*Real.sqrt (∑x,m3 p x*v x^2)
  have hp' : (16:ℝ)≤p := by exact_mod_cast hp
  have hp3 : 3≤p := by omega
  have ha : 0≤A := mul_nonneg (one_div_nonneg.mpr (Nk_pos hE).le) (by norm_num)
  have hh := raw_norm_scalars hE hp h3
  change 0≤A-B ∧ ((A-B)*((p:ℝ)*r)+2*A*r)*R≤5/((p:ℝ)*r) at hh
  have hS0 : 0≤S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hN0 : 0≤N := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp0 : (0:ℝ)≤p := Nat.cast_nonneg _
  have hr : 0≤r := Real.sqrt_nonneg _
  have hK : 0≤(A-B)*((p:ℝ)*r)+2*A*r := add_nonneg (mul_nonneg hh.1 (mul_nonneg hp0 hr)) (mul_nonneg (mul_nonneg (by norm_num) ha) hr)
  have hR : 0≤R := mul_nonneg (by linarith) (M3_pos hp3).le
  have hs := sqrt_scale (K:=1) (c:=R) (by norm_num) hR (red_sq_m3 hp3 u) (red_sq_m3 hp3 v)
  simp only [one_mul,mul_assoc] at hs
  change S≤R*N at hs
  have hb : |posPart u v|≤(p:ℝ)*r*S :=
    (bCD h3 (red_offDiag u) (red_offDiag v) (red_sum_zero hp3 hu) (red_sum_zero hp3 hv)).trans_eq (by dsimp [S,r];ring)
  have hc : |collC u v|≤r*S := (bCz h3 (red u) (red v)).trans_eq (by dsimp [S,r];ring)
  have hd : |collD u v|≤r*S := (bDz h3 (red u) (red v)).trans_eq (by dsimp [S,r];ring)
  have hraw : chg1 (P3 hE) (P3 hE) (1/2) (-1/2) 0 u v-lead u v=(A-B)*posPart u v-A*collC u v-A*collD u v := by
    rw [raw_eq hE h3]
    dsimp [lead,A,B]
    ring
  rw [hraw]
  calc _ ≤ |(A-B)*posPart u v|+|A*collC u v|+|A*collD u v| :=
         (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
       _ ≤ ((A-B)*((p:ℝ)*r)+2*A*r)*S := by
         simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hh.1]
         have h1 := mul_le_mul_of_nonneg_left hb hh.1
         have h2 := mul_le_mul_of_nonneg_left hc ha
         have h3 := mul_le_mul_of_nonneg_left hd ha
         linarith only [h1,h2,h3]
       _ ≤ ((A-B)*((p:ℝ)*r)+2*A*r)*(R*N) := mul_le_mul_of_nonneg_left hs hK
       _ ≤ (5/((p:ℝ)*r))*N := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hh.2 hN0
       _ = _ := by dsimp [N,r];ring

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
