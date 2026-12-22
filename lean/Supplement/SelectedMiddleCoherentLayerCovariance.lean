module

public import Supplement.SelectedMiddleCoherentLayerRectangle
public import Supplement.SelectedMiddleCoherentLayerTriangleMaps
public import Supplement.SelectedMiddleCoherentLayerTriangleSupports
public import Sarkozy.PositiveRoots.CoherentOffdiagPhysical

/-! The actual one- and two-auxiliary character traces on opposite component
triangles, multiplied by all twelve physical layer factors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD
open Sarkozy.SpectralC.TwoLabel Sarkozy.PartV Sarkozy.PartV.CoherentDictionary
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

theorem slice_abs (l b : Bool) (S : Support) (x : Triple p) (z : ZMod p) :
    |sliceFeature l b S x z|≤1 := abs_prod_chiRe_le (slice l b S) x z

theorem one_trace_ip (S : Support) (b : Bool) (x y : L21.Half→ZMod p) :
    trace S (L21.cut.glue x y)/(p:ℝ) =
    let a := restrictTriangle b x
    let a' := restrictTriangle (!b) y
    let d := restrictTriangle (!b) x
    let d' := restrictTriangle b y
    ip (fieldLaw p) (fun z => sliceFeature true b S a z * sliceFeature true (!b) S d z)
      (fun z => sliceFeature false (!b) S a' z * sliceFeature false b S d' z) := by
  change (∑ z, evaluation S (L21.cut.glue x y) z)/(p:ℝ)=_
  simp_rw [evaluation_triangles S b]
  simp only [ip,fieldLaw,FiniteLaw.expect_uniform,ZMod.card]

theorem crossed_trace_form (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (S : Support) (b : Bool)
    (hs : (slice true b S).Nonempty) (hs' : (slice false (!b) S).Nonempty) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y=>Cx.prodKer L21.cut x y*(trace S (L21.cut.glue x y)/(p:ℝ))) f g|
      ≤ (4225/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  let r := (Real.sqrt p)⁻¹
  have hr : 0≤r := by dsimp [r];positivity
  have r2 : r^2=(p:ℝ)⁻¹ := (prime_radius hp).2.1
  have h := physical_crossed_gram hp h3 w hn b (fieldLaw p)
    (sliceFeature true b S) (sliceFeature false (!b) S) (sliceFeature true (!b) S) (sliceFeature false b S)
    (slice_abs _ _ _) (slice_abs _ _ _) hr hr
    (fun F => r2.symm ▸ triangle_star_gram h3 _ hs F)
    (fun F => r2.symm ▸ triangle_star_gram h3 _ hs' F) f g
  simp_rw [one_trace_ip S b]
  exact h.trans_eq (by rw [div_eq_mul_inv,←r2];ring)

noncomputable def actPair (l b : Bool) (S T : Support) :=
  gatedDouble (p:=p) (slice l b S) (slice l b T)
noncomputable def otherPair (l b : Bool) (S T : Support) :=
  rawPairFeature (p:=p) (slice l b S) (slice l b T)

theorem two_trace_ip (S T : Support) (b : Bool) (x y : L21.Half→ZMod p) (hx : Function.Injective x) (hy : Function.Injective y) :
    offdiagTraceProduct S T (L21.cut.glue x y) =
    let π := (fieldLaw p).product (fieldLaw p)
    (p:ℝ)*ip π
      (fun z=>actPair true b S T (restrictTriangle b x) z*otherPair true (!b) S T (restrictTriangle (!b) x) z)
      (fun z=>actPair false (!b) S T (restrictTriangle (!b) y) z*otherPair false b S T (restrictTriangle b y) z) := by
  let a := restrictTriangle b x
  let c := restrictTriangle (!b) x
  let a' := restrictTriangle (!b) y
  let c' := restrictTriangle b y
  have he (u v : ZMod p) :
      (actPair true b S T a (u,v)*otherPair true (!b) S T c (u,v))*
      (actPair false (!b) S T a' (u,v)*otherPair false b S T c' (u,v)) =
      if u=v then 0 else evaluation S (L21.cut.glue x y) u*evaluation T (L21.cut.glue x y) v := by
    rw [evaluation_triangles S b,evaluation_triangles T b]
    simp only [actPair,otherPair,a,c,a',c',gatedDouble,restrictTriangle_inj _ _ hx,restrictTriangle_inj _ _ hy,ite_true,
      rawPairFeature,offdiagFeature,sliceFeature,StarMatrix.psi]
    split_ifs <;> ring
  dsimp only
  unfold ip
  rw [FiniteLaw.expect_product]
  change _=(p:ℝ)*(fieldLaw p).expect (fun u=>(fieldLaw p).expect (fun v=>
    (actPair true b S T a (u,v)*otherPair true (!b) S T c (u,v))*
    (actPair false (!b) S T a' (u,v)*otherPair false b S T c' (u,v))))
  simp_rw [he]
  simp only [fieldLaw,FiniteLaw.expect_uniform,ZMod.card,←sum_div]
  unfold offdiagTraceProduct
  have pp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

theorem offdiag_pair_form (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (sc tc : Support × ℚ)
    (hs : sc∈dictionary39) (ht : tc∈dictionary39) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y => Cx.prodKer L21.cut x y*offdiagTraceProduct sc.1 tc.1 (L21.cut.glue x y)) f g|
      ≤ (16900/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  obtain ⟨b,⟨hS,hT,hcard⟩,⟨hS',hT',hcard'⟩⟩ := slice_pairs sc hs tc ht
  let π := (fieldLaw p).product (fieldLaw p)
  let S := sc.1
  let T := tc.1
  let K := fun x y => Cx.prodKer L21.cut x y*ip π
      (fun z=>actPair true b S T (restrictTriangle b x) z*otherPair true (!b) S T (restrictTriangle (!b) x) z)
      (fun z=>actPair false (!b) S T (restrictTriangle (!b) y) z*otherPair false b S T (restrictTriangle b y) z)
  have h := physical_crossed_gram hp h3 w hn b π (actPair true b S T) (actPair false (!b) S T)
    (otherPair true (!b) S T) (otherPair false b S T) (rawPairFeature_abs _ _) (rawPairFeature_abs _ _)
    (by positivity : 0≤2*(p:ℝ)⁻¹) (by positivity : 0≤2*(p:ℝ)⁻¹)
    (triangle_double_gram four (by omega) _ _ hS hT hcard)
    (triangle_double_gram four (by omega) _ _ hS' hT' hcard') f g
  have eq : kernelForm μ μ (fun x y=>Cx.prodKer L21.cut x y*offdiagTraceProduct S T (L21.cut.glue x y)) f g =
      kernelForm μ μ (fun x y=>(p:ℝ)*K x y) f g := by
    apply kernelForm_support;intro x y hx hy
    rw [two_trace_ip S T b x y (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hx) (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hy)]
    dsimp only [K];ring
  rw [eq,PositiveRoots.kernelForm_smul,abs_mul,abs_of_nonneg (Nat.cast_nonneg p)]
  have pp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg p)).trans_eq (by field_simp;ring)

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
