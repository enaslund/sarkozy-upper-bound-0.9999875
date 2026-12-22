module

public import Supplement.SelectedMiddleRootFold

/-! A one-sided bound for the two physical Paley features of the F21 operator.
The sum of the two feature maps has an exact squared norm under the actual
half marginal. The adjoint estimate pays for the negative part of the
leading operator, including the positive correction of order 1/p. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Matrix Sarkozy.PartV Sarkozy.Labellings Sarkozy.PrimeGram Sarkozy.SignedComponents
  Sarkozy.MiddleRecords Sarkozy.TraceMixing Sarkozy.Recentering

section Physical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "nF" => (Fintype.card F : ℝ)

private theorem physical_cross (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h7 : 7 ≤ nF) (h : F → ℝ) (hh : ∑ a, h a = 0) :
    (∑ a, ∑ b, m02 a b * (h a * paleyOp h b)) = -(uip h h) / (nF - 1) := by
  have h0 : nF ≠ 0 := by linarith
  have h1 : nF - 1 ≠ 0 := by linarith
  have e (a : F) : ∑ b, m02 a b * (h a * paleyOp h b) =
      -(nF⁻¹ / (nF - 1)) * (h a * h a + h a * paleyOp h a) := by
    have hc := V0m_V2 hR h3 h7 (paleyOp h) (paleyOp_mean hR h) a
    rw [paleyOp_sq hR h3 h hh a, condOp] at hc
    rw [show (∑ b, m02 a b * (h a * paleyOp h b)) =
      nF⁻¹ * h a * (nF * ∑ b, m02 a b * paleyOp h b) by
        field_simp
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring]
    rw [hc]
    field_simp
    ring
  simp only [e, ← mul_sum, sum_add_distrib, sum_mul_paleyOp_self h3 h, add_zero, uip]
  ring

private theorem synthesis_square (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (h19 : 19 ≤ Fintype.card F)
    (h : F → ℝ) (hh : ∑ a, h a = 0) :
    let u := fun x => V0 h x + √nF * A1 h x
    mip (m0 hne).weight u u = 2 * (1 - √nF / (nF - 1)) * uip h h := by
  dsimp only
  have h7 : 7 ≤ nF := by exact_mod_cast (by omega : 7 ≤ Fintype.card F)
  have hZ := (oldZ_pos hR h3 h7).ne'
  have hp := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card F) : 0 ≤ nF)
  have h0 := diag0 hR h3 h7 h
  have h2 := diag2 hR h3 h7 h hh
  rw [← sum_m0 hne hR h3 h19] at h0 h2
  have hc := sum_m0 hne hR h3 h19 (fun a _ c => h a * paleyOp h c)
  rw [Iw_pair02 hZ (fun a c => h a * paleyOp h c), mul_div_cancel_left₀ _ hZ,
    physical_cross hR h3 h7 h hh] at hc
  rw [unifNormSq_eq_uip] at h0 h2
  calc _ = (∑ x, (m0 hne).weight x * (h (x 0))^2) +
        (∑ x, (m0 hne).weight x * (nF * paleyOp h (x 2)^2)) +
        (2 * √nF) * ∑ x, (m0 hne).weight x * (h (x 0) * paleyOp h (x 2)) := by
          unfold mip V0 A1
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          linear_combination (m0 hne).weight x * (paleyOp h (x 2))^2 * hp
       _ = _ := by rw [h0, h2, hc]; ring

/-- A physical one-sided bound for the leading operator, valid on every
function on the two-layer half, including functions of nonzero mean. -/
theorem physical_leading_lower (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (h19 : 19 ≤ Fintype.card F)
    (f : (Fin 3 → F) → ℝ) :
    (nF⁻¹ - (√nF)⁻¹) * mip (m0 hne).weight f f ≤ oForm (m0 hne).weight f f := by
  let m := (m0 hne).weight
  let w := Wa m f
  let b := Ba m 0 f
  let s := √nF
  let h := fun a => w a + s * b a
  let u := fun x => V0 h x + s * A1 h x
  have hn : 0 < nF := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < s := Real.sqrt_pos.mpr hn
  have h19' : (19 : ℝ) ≤ nF := by exact_mod_cast h19
  have hn1 : 0 < nF - 1 := by linarith
  have hh : ∑ a, h a = 0 := by
    simp only [h, sum_add_distrib, ← mul_sum, w, b, sum_Wa, sum_Ba, mul_zero, add_zero]
  have huu := synthesis_square hne hR h3 h19 h hh
  change mip m u u = 2 * (1 - s / (nF - 1)) * uip h h at huu
  have huf : mip m u f = uip h h := by
    calc mip m u f = mip m (V0 h) f + s * mip m (A1 h) f := by
          unfold u mip
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => by ring
         _ = _ := by
           rw [adj_spec m V0_kernel hh, adj_spec m A1_kernel hh]
           change uip h w + s * uip h b = uip h (fun a => w a + s * b a)
           unfold uip
           simp only [mul_add, sum_add_distrib, mul_sum]
           congr 1
           exact sum_congr rfl fun a _ => by ring
  have hcs := mip_sq_le (m0 hne).nonneg u f
  rw [huf, huu] at hcs
  have hc : uip h h ≤ 2 * (1 - s / (nF - 1)) * mip m f f := by
    have hN := mip_self_nonneg (m0 hne).nonneg f
    have hrate : 0 ≤ 1 - s / (nF - 1) := by
      rw [sub_nonneg, div_le_one hn1]
      apply Real.sqrt_le_iff.mpr
      exact ⟨hn1.le, by nlinarith [mul_nonneg (by linarith : 0 ≤ nF-3) hn.le]⟩
    rcases (uip_self_nonneg h).eq_or_lt with hz | hpos
    · rw [← hz]; exact mul_nonneg (mul_nonneg (by norm_num) hrate) hN
    · apply le_of_mul_le_mul_left (a := uip h h) _ hpos
      nlinarith
  have hpol : 4 * s * uip b w ≤ uip h h := by
    have hz := uip_self_nonneg (fun a => w a - s*b a)
    have ident : uip h h = 4*s*uip b w + uip (fun a => w a-s*b a) (fun a => w a-s*b a) := by
      unfold uip h
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    linarith
  have hinv : nF⁻¹ ≤ (nF - 1)⁻¹ := inv_anti₀ hn1 (by linarith)
  have hN := mip_self_nonneg (m0 hne).nonneg f
  change _ ≤ -(uip b w + uip w b)
  rw [uip_comm w b]
  change (nF⁻¹ - s⁻¹) * mip m f f ≤ _
  apply le_of_mul_le_mul_left (a := s) _ hs
  have hi := mul_le_mul_of_nonneg_right hinv hN
  have hi' := mul_le_mul_of_nonneg_left hi hs.le
  have he : s * ((nF⁻¹ - s⁻¹) * mip m f f) = s * nF⁻¹ * mip m f f - mip m f f := by
    field_simp
  rw [he]
  simp only [div_eq_mul_inv] at hc
  linarith

end Physical

open Sarkozy.SignedDecomp Sarkozy.SignedEstimates

/-- The collision constant in the paper, evaluated at the selected piece start. -/
noncomputable def collisionPrice (i : Fin 33) : ℝ :=
  cColS (q i) (r i) (√(1 - eZero (q i)))

private theorem ro_factored (x t e g c : ℝ) :
    roC x t e g c = 2 / ((1-x)*(1-2*x)*(1-e)) + c +
      e / (1-e)^2 * (e/x) + (2+e) / (1-e)^2 * (e/x) * g * t := by
  unfold roC cgC DgC
  rw [div_pow]
  ring

private theorem eo_at_piece (i : Fin 33) (p : ℕ) [Fact p.Prime] (hX : pieceStart i ≤ p) :
    eoC (p : ℝ)⁻¹ (√(p : ℝ))⁻¹ (e0 p) (gammaW (F := ZMod p)) (collisionPrice i) ≤
      eo (q i) (r i) := by
  let X : ℝ := pieceStart i
  let x := (p : ℝ)⁻¹
  let y := X⁻¹
  let t := (√(p : ℝ))⁻¹
  let T : ℝ := r i
  let e := e0 p
  let E := e0 X
  let g := gammaW (F := ZMod p)
  let G := GammaA y T
  let c := collisionPrice i
  have hXi : 2^24 ≤ pieceStart i := (table_check i).1
  have hXT : (2:ℝ)^24 ≤ X := by dsimp [X]; exact_mod_cast hXi
  have hXP : X ≤ (p : ℝ) := by dsimp [X]; exact_mod_cast hX
  have hX5 : 5 ≤ X := by linarith
  have hP5 : (5:ℝ) ≤ p := by linarith
  have hY : (q i : ℝ) = y := by unfold q y X; push_cast; rw [one_div]
  have hx : 0 < x := by dsimp [x]; exact inv_pos.mpr (by linarith)
  have hy : 0 < y := by dsimp [y]; exact inv_pos.mpr (by linarith)
  have hxy : x ≤ y := inv_anti₀ (by linarith : 0 < X) hXP
  have hy1000 : y ≤ 1/1000 := by
    dsimp [y]; rw [one_div]; apply inv_anti₀ (by norm_num); linarith
  have h19 : (19 : ℝ) ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; linarith
  have hT : 0 < (↑(pieceStart i).sqrt : ℝ) := by
    apply Nat.cast_pos.mpr
    rw [Nat.sqrt_pos]; omega
  have ht : 0 < t := by dsimp [t]; positivity
  have htT : t ≤ T := by
    have hs : (↑(pieceStart i).sqrt : ℝ)^2 ≤ (p : ℝ) := by
      exact_mod_cast (Nat.sqrt_le' (pieceStart i)).trans hX
    unfold t T r
    push_cast
    rw [one_div]
    apply inv_anti₀ hT
    exact (Real.le_sqrt hT.le (Nat.cast_nonneg p)).mpr hs
  have he : 0 ≤ e := by
    dsimp [e, e0]
    have h3 : 0 < (p : ℝ)-3 := by linarith
    have h4 : 0 < (p : ℝ)-4 := by linarith
    positivity
  have heE : e ≤ E := e0_le hX5 hXP
  have hE := e0_lt hXT
  have hdenE : 0 < 1-E := by dsimp [E]; linarith
  have hdene : 0 < 1-e := by linarith
  have hEy : eZero y = E := eZero_inv hX5
  have he0 : 0 ≤ e/x := div_nonneg he hx.le
  have hu : e/x ≤ E/y := u_le hX5 hXP
  have H₁ : 0 < 1-y := by linarith
  have H₂ : 0 < 1-2*y := by linarith
  have H₄ : 0 < 1-4*y := by linarith
  have H₁' : 0 < 1-x := by linarith
  have H₂' : 0 < 1-2*x := by linarith
  have H₄' : 0 < 1-4*x := by linarith
  have H₁₄ : 0 < 1-14*y := by linarith
  have H₁₄' : 0 < 1-14*x := by linarith
  have hg0 : 0 ≤ g := gammaW_nonneg (by linarith : 7 ≤ (Fintype.card (ZMod p) : ℝ))
  have hTpos : 0 < T := ht.trans_le htT
  have hEpos : 0 ≤ E := he.trans heE
  have hg : g ≤ G := by
    have hp := gammaW_le (F := ZMod p) (by linarith : 7 ≤ (Fintype.card (ZMod p) : ℝ))
    rw [ZMod.card, one_div, Real.sqrt_inv] at hp
    refine hp.trans ?_
    change GammaA x t ≤ GammaA y T
    unfold GammaA
    gcongr
  have hc : 0 ≤ c := by
    change 0 ≤ cColS (q i) (r i) _
    rw [hY, cColS, hEy]
    change 0 ≤ (56119/10000 * (1+2*(T+y)/(1-y)+2*y*(1+T)/((1-y)*(1-2*y)))+
      2/((1-y)*(1-2*y))*(12*T+y)+288*y/(1-y))/(1-E)+
      17*(2*E/((1-E)*√(1-E))+E^2/(1-E)^2)
    have := he.trans heE
    have := ht.le.trans htT
    positivity
  have hGpos : 0 ≤ G := hg0.trans hg
  have hro0 : 0 ≤ roC x t e g c := by rw [ro_factored]; positivity
  have hro : roC x t e g c ≤ roC y T E G c := by
    rw [ro_factored, ro_factored]
    gcongr
  have hroG : 0 ≤ roC y T E G c := hro0.trans hro
  have hfinal : eoC x t e g c ≤ eoC y T E G c := by
    unfold eoC noC
    gcongr
  refine hfinal.trans_eq ?_
  rw [eo, hY]
  change eoC y T E (GammaA y T) (cColS (q i) T _) = eoS y T _ _
  rw [hY, ← hEy]
  change eoC y T (eZero y) (GammaA y T) (cColS y T _) = eoS y T (GammaA y T) (cColS y T _)
  unfold eoS eoC noC roS roC cgC DgC
  rw [div_pow]


/-- The remaining analytic input for the physical F21 estimate can be taken
to be the centered collision kernel alone, at the published piece price. -/
def SharpCollisionEstimate (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    ∀ (hne : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty),
      CollisionBound hne (collisionPrice i)

private theorem selected_radii (i : Fin 33) (p : ℕ) (hX : pieceStart i ≤ p) :
    0 < (q i : ℝ) ∧ (q i : ℝ) ≤ 1/1000 ∧ (√(p : ℝ))⁻¹ ≤ (r i : ℝ) := by
  have hXi : 2^24 ≤ pieceStart i := (table_check i).1
  have hX' : (2:ℝ)^24 ≤ pieceStart i := by exact_mod_cast hXi
  have hpos : 0 < (↑(pieceStart i).sqrt : ℝ) := by
    exact_mod_cast (Nat.sqrt_pos.mpr (by omega : 0 < pieceStart i))
  unfold q r
  push_cast
  simp only [one_div]
  refine ⟨inv_pos.mpr (by linarith), inv_anti₀ (by norm_num) (by linarith), inv_anti₀ hpos ?_⟩
  apply (Real.le_sqrt hpos.le (Nat.cast_nonneg p)).mpr
  exact_mod_cast (Nat.sqrt_le' (pieceStart i)).trans hX

theorem nonInvariant_of_collision {i : Fin 33} (hC : SharpCollisionEstimate i) :
    NonInvariantPrimeEstimate i := by
  intro p _ h3 hX hY hne f hf
  have hXi : 2^24 ≤ pieceStart i := (table_check i).1
  have hR : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h3' : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have h19 : 19 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hcenter := centered_of_orbitMean_zero hne hf
  have hDecomp := oldDecomp_of_inputs hne hR h3' h19 (abBound hR h3' h19)
    (hC p h3 hX hY hne) f f hcenter hcenter
  have hN := mip_self_nonneg (m0 hne).nonneg f
  have hnrm : nrm (m0 hne) f ^ 2 = mip (m0 hne).weight f f := by
    rw [Cuts.nrm_sq_eq]; unfold ip FiniteLaw.expect mip
    exact sum_congr rfl fun x _ => by ring
  rw [ZMod.card, Real.mul_self_sqrt hN, ← jointForm_eq] at hDecomp
  have hL := physical_leading_lower hne hR h3' h19 f
  rw [ZMod.card] at hL
  have hD := ((abs_le.mp hDecomp).1)
  have hE := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (eo_at_piece i p hX) (by positivity : 0 ≤ (p : ℝ)⁻¹)) hN
  obtain ⟨hq,hq1000,hr⟩ := selected_radii i p hX
  have hS : 0 ≤ (√(p : ℝ))⁻¹ := by positivity
  have heo := eo_ge hq hq1000 (hS.trans hr)
  have heq : (p : ℝ)⁻¹ = (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p)]
  have hdisc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ eo (q i) (r i) - 1)) hS) hN
  unfold coefficient
  rw [hnrm]
  rw [heq] at hD hL hE
  linarith

end Sarkozy.RecordInduction.VerifiedFold

namespace Sarkozy.RecordInduction.Selected

/-- Physical selected prime inputs with the sharp centered collision estimate
substituted for the entire middle F21 kernel. -/
structure CollisionOperatorInputs : Prop where
  middleCollision : ∀ i, VerifiedFold.SharpCollisionEstimate i
  middleRootPrime : MiddleRoot.PrimeEstimates
  upperBands : UpperPrime.ActiveBandPrimeInputs

theorem CollisionOperatorInputs.toOrbit (h : CollisionOperatorInputs) : OrbitOperatorInputs :=
  ⟨fun i => VerifiedFold.nonInvariant_of_collision (h.middleCollision i), h.middleRootPrime, h.upperBands⟩

end Sarkozy.RecordInduction.Selected

