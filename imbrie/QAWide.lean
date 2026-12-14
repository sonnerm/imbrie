import imbrie.QRYShM
import imbrie.QPGeoFzDef
import imbrie.QPPiv9bSafe
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRYCPiv

/-! # Larger separation at the least live clock
Use the spare radius in the free-site test for a larger direct margin.
For the two-leg estimate we also use the pad gain between clocks.
These estimates keep the booking and the gate support unchanged. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.FH

namespace QAWide
open QRYShM QPGeoFz QPPiv9b QPBXTCCls QPClsWin QRYC

section Margin
variable (F : QPRun.RuleFam) (γ : ℝ) {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow} {R : Set ℤ} {b : BirthRec} {a sep : ℕ → ℕ}
theorem boxU_far (G : GeoHyp c.hist h.t a sep) {pd : ℕ} (hpd : padK F γ b.k = pd)
    (hsepb : (pd : ℤ) + 101730 * a b.k < sep (a b.k))
    (hR : ∀ z : ℤ, b.B.lo - (pd + 101730 * a b.k) ≤ z → z ≤ b.B.hi + (pd + 101730 * a b.k) → z ∈ R)
    (hfree : ∀ y ∈ R, ¬ FreeAt c h y) (hb : LiveAt c.hist h.t b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h R P → b.k ≤ P.k) :
    ∀ y ∈ S0 c h, y ∉ qS b → ∀ q ∈ boxU F γ b, 100446 * (a b.k : ℤ) < |q - y| := by
  intro y hy hyq q hq
  have hbS := G.BS b hb.1
  have hgl := G.gl b hb.1
  have hl := len_eq b.S
  have hgl' : ((b.S.len : ℕ) : ℤ) ≤ ((216 * a b.k : ℕ) : ℤ) := by exact_mod_cast hgl
  push_cast at hgl'
  simp only [qS, Finset.mem_Icc] at hyq
  simp only [boxU, Finset.mem_Icc, hpd] at hq
  have h1 := le_abs_self (q - y)
  have h2 := neg_abs_le (q - y)
  have hBl := b.B.le
  unfold PP.Iv.Sub at hbS
  have sep' : (↑(pd + 100000 * a b.k) : ℤ) + 1730 * a b.k < sep (a b.k) := by
    push_cast
    omega
  rcases s0_far (G := G) sep' (fun z h1 h2 => hR z (by push_cast at h1; omega) (by push_cast at h2; omega)) hfree hb hmin y hy with hin | hr | hl'
  · exact absurd hin hyq
  · omega
  · omega

theorem legs_far (G : GeoHyp c.hist h.t a sep) {pd : ℕ} (hpd : padK F γ b.k = pd)
    (hsepb : (pd : ℤ) + 101730 * a b.k < sep (a b.k))
    (hR : ∀ z : ℤ, b.B.lo - (pd + 101730 * a b.k) ≤ z → z ≤ b.B.hi + (pd + 101730 * a b.k) → z ∈ R)
    (hfree : ∀ y ∈ R, ¬ FreeAt c h y) (hb : LiveAt c.hist h.t b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h R P → b.k ≤ P.k)
    {b' : BirthRec} (hb' : b' ∈ c.hist) (hk : b'.k < b.k)
    (hroom : padK F γ b'.k + 216 * a b'.k + 4096 * a b.k ≤ pd)
    (hnot : ¬ boxU F γ b' ⊆ boxU F γ b) :
    ∀ q ∈ boxU F γ b, ∀ z ∈ qS b', ∀ w ∈ gS b', ∀ y ∈ S0 c h,
      4096 * (a b.k : ℤ) ≤ |q - z| + |w - y| := by
  intro q hq z hz w hw y hy
  have hbS := G.BS b hb.1
  have hgl := G.gl b hb.1
  have hl := len_eq b.S
  have hgl' : ((b.S.len : ℕ) : ℤ) ≤ ((216 * a b.k : ℕ) : ℤ) := by exact_mod_cast hgl
  push_cast at hgl'
  have hbS' := G.BS b' hb'
  have hgl2 := G.gl b' hb'
  have hl2 := len_eq b'.S
  have hgl2' : ((b'.S.len : ℕ) : ℤ) ≤ ((216 * a b'.k : ℕ) : ℤ) := by exact_mod_cast hgl2
  push_cast at hgl2'
  have hr := G.ratio b.k b'.k hk
  have hr' : 17 * (a b'.k : ℤ) ≤ 10 * a b.k := by exact_mod_cast hr
  have hroom' : ((padK F γ b'.k + 216 * a b'.k + 4096 * a b.k : ℕ) : ℤ) ≤ (pd : ℤ) := by
    exact_mod_cast hroom
  push_cast at hroom'
  unfold PP.Iv.Sub at hbS hbS'
  simp only [qS, gS, Finset.mem_Icc] at hz hw
  have hq' := hq
  simp only [boxU, Finset.mem_Icc, hpd] at hq'
  have a1 := le_abs_self (q - z); have a2 := neg_abs_le (q - z)
  have a3 := le_abs_self (w - y); have a4 := neg_abs_le (w - y)
  have hBl := b.B.le
  by_cases hyq : y ∈ qS b
  · simp only [qS, Finset.mem_Icc] at hyq
    by_contra hlt
    apply hnot
    intro x hx
    simp only [boxU, Finset.mem_Icc, hpd] at hx ⊢
    omega
  · have := boxU_far F γ G hpd hsepb hR hfree hb hmin y hy hyq q hq
    rcases abs_cases (q - y) with ⟨e5, _⟩ | ⟨e5, _⟩ <;> omega

end Margin

/-! ## The pad difference at F3g -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **The pad room of `legs_far` at F3g** (with `a = aFg`): `padK b' + 216 a_{b'} + 4096 a_b ≤ padK b`. -/
theorem padRoom_F3g {k' k : ℕ} (hk : k' < k) :
    padK (QXFinal3.F3g Crec P q) γ k' + 216 * QRYC.aFg Crec P q k' + 4096 * QRYC.aFg Crec P q k ≤
      padK (QXFinal3.F3g Crec P q) γ k := by
  have h := padK_diff_F3g (Crec := Crec) (P := P) (q := q) (γ := γ) hk
  have hr := QRYC.aF_ratiog (Crec := Crec) (P := P) (q := q) k k' hk
  omega

end F3g

/-! ## `safeK⁺` -/

section Plus
variable (F : QPRun.RuleFam) (γ : ℝ)

def safe (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow) (b : BirthRec) : Prop :=
  safeK F γ 1024 c h b ∧ safeKP F γ 4096 c h b

theorem safe_of_minLive {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow} {R : Set ℤ} {b : BirthRec} {a sep : ℕ → ℕ}
    (G : GeoHyp c.hist h.t a sep) {pd : ℕ} (hpd : padK F γ b.k = pd)
    (hm : (F.P γ).a (b.k + 1) = a b.k)
    (hsepb : (pd : ℤ) + 101730 * a b.k < sep (a b.k))
    (hR : ∀ z : ℤ, b.B.lo - (pd + 101730 * a b.k) ≤ z → z ≤ b.B.hi + (pd + 101730 * a b.k) → z ∈ R)
    (hfree : ∀ y ∈ R, ¬ FreeAt c h y) (hb : LiveAt c.hist h.t b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h R P → b.k ≤ P.k)
    (hroom : ∀ b' ∈ c.hist, b'.k < b.k → padK F γ b'.k + 216 * a b'.k + 4096 * a b.k ≤ pd) :
    safe F γ c h b := by
  have hbase := safeK_of_minLive F γ G hpd hm (by omega)
    (fun z h1 h2 => hR z (by omega) (by omega)) hfree hb hmin
  refine ⟨⟨hbase.1, ?_, ?_⟩, hbase, ?_⟩
  · linarith [hbase.2.1]
  · intro q hq y hy
    rw [Finset.mem_sdiff] at hy
    have hh := boxU_far F γ G hpd hsepb hR hfree hb hmin y hy.1 hy.2 q hq
    rw [hm]
    have hd : 1024 * (a b.k : ℤ) + 1 ≤ |q - y| := by omega
    exact_mod_cast hd
  intro b' hb' _ hk hnot q hq z hz w hw y hy
  have := legs_far F γ G hpd hsepb hR hfree hb hmin hb' hk (hroom b' hb' hk) hnot q hq z hz w hw y hy
  rw [hm]
  exact_mod_cast this


end Plus

def geo (F : QPRun.RuleFam) (γ : ℝ) (ι : QPT2Cat.T2Class → QPT2Cat.KRow → BirthRec → Prop) : QPBXTCCertP.DRGeoP :=
  ⟨fun c h k => distK c h k / 512, 1, safe F γ, ι⟩

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem pivSafe (ι : QPT2Cat.T2Class → QPT2Cat.KRow → BirthRec → Prop) (hγ : (QXFinal3.F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ) (k : QUY2Erase.YConsts) (pr : ClsPar)
    (hKA : QPDRP9.cQneed (QXFinal3.F3g Crec P q) ≤ pr.KA) (zs ps : ZsO (QXFinal3.F3g Crec P q) γ) :
    QPPiv9a.PivSafeE (QXFinal3.F3g Crec P q) γ cut (geo (QXFinal3.F3g Crec P q) γ ι) k pr zs ps := by
  intro L ω j i t hf τ hτ hne x hx hn s hnf
  let H := histF (QXFinal3.F3g Crec P q) γ L ω j i
  let c := recY (QXFinal3.F3g Crec P q) γ k (clsW (QXFinal3.F3g Crec P q) γ pr zs ps) L ω j i t τ
  let R := regW (QXFinal3.F3g Crec P q) γ pr ω j i τ x.2 s
  have hcH : c.hist = H := hist_recC
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, hpst, -⟩ := clsNW_none_iff.mp hn'
  have hact : (QPBXTCCert.act x.2).Nonempty := act_ne_of_not_thin (hthin x.2 (mem_rowsAt hx))
  have hKA0 : 0 ≤ pr.KA := le_trans (by rw [QUConst.cQneed_F3g]; norm_num) hKA
  have G := geoHyp_histFg hγ hf.1 L j i x.2.t
  -- a live candidate exists: the endpoint is active and not free
  have hfree : ∀ y ∈ R, ¬ FreeAt c x.2 y := hnf
  have cover : ∀ y ∈ QPBXTCCert.act x.2, y ∈ R → ∃ P', LiveAt H x.2.t P' ∧ CandIn x.2 R P' ∧ QPBXTCCert.InQ P' y := by
    intro y hy hyR
    have h1 := hfree y hyR
    simp only [FreeAt, not_and, not_forall, not_not] at h1
    obtain ⟨Q, hQ, hQt, hQy⟩ := h1 hy
    rw [hcH] at hQ
    obtain ⟨P', hP, -, hsub⟩ := G.absorb Q hQ hQt
    have hPy : QPBXTCCert.InQ P' y := ⟨hsub.1.trans hQy.1, hQy.2.trans hsub.2⟩
    exact ⟨P', hP, ⟨hP.2.1, y, hy, hyR, hPy⟩, hPy⟩
  have hex : ∃ n, ∃ P', LiveAt H x.2.t P' ∧ CandIn x.2 R P' ∧ P'.k = n := by
    obtain ⟨P', hP, hc, -⟩ := cover _ (endS_mem hact s) (mem_reg_self _)
    exact ⟨_, P', hP, hc, rfl⟩
  obtain ⟨b, hb, hbc, hbk⟩ := Nat.find_spec hex
  have hmin : ∀ P', LiveAt H x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := by
    intro P' hP hc
    rw [hbk]
    exact Nat.find_min' hex ⟨P', hP, hc, rfl⟩
  refine ⟨b, hb.1, hbc, ?_⟩
  show safe (QXFinal3.F3g Crec P q) γ c x.2 b
  -- the component contains the `K_A a_b`-neighbourhood of `B_b`
  obtain ⟨-, y0, hy0, hy0R, hy0q⟩ := hbc
  have hcs : b ∈ csW (QXFinal3.F3g Crec P q) γ ω j i τ := cand_mem_coresW hx (tagged_spec hx).2 hpst hb.1 hy0 hy0q
  have hpad := pad_le_F3g (Crec := Crec) (P := P) (q := q) (γ := γ) b.k
  have hR : ∀ z : ℤ, b.B.lo - (padK (QXFinal3.F3g Crec P q) γ b.k + 101730 * aFg Crec P q b.k) ≤ z →
      z ≤ b.B.hi + (padK (QXFinal3.F3g Crec P q) γ b.k + 101730 * aFg Crec P q b.k) → z ∈ R := by
    intro z h1 h2
    refine gd_sub_reg hcs hy0R (gd_of_inQ hKA0 hy0q) ?_
    have htg : (tgF (QXFinal3.F3g Crec P q) γ b : ℝ) = (aFg Crec P q b.k : ℕ) := rfl
    have hc : QPDRP9.cQneed (QXFinal3.F3g Crec P q) = 1784109 / 7 := QUConst.cQneed_F3g (Crec := Crec) P q
    have hpadR : ((padK (QXFinal3.F3g Crec P q) γ b.k : ℕ) : ℝ) ≤ 42371 * ((aFg Crec P q b.k : ℕ) : ℝ) := by exact_mod_cast hpad
    have ha0 : (0 : ℝ) ≤ ((aFg Crec P q b.k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hK : (144101 : ℝ) ≤ pr.KA := by rw [hc] at hKA; linarith
    have hmul : (144101 : ℝ) * ((aFg Crec P q b.k : ℕ) : ℝ) ≤ pr.KA * ((aFg Crec P q b.k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hK ha0
    have h1' : ((b.B.lo : ℤ) : ℝ) - (((padK (QXFinal3.F3g Crec P q) γ b.k : ℕ) : ℝ) + 101730 * ((aFg Crec P q b.k : ℕ) : ℝ)) ≤ z := by
      have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this ⊢; linarith
    have h2' : (z : ℝ) ≤ ((b.B.hi : ℤ) : ℝ) + (((padK (QXFinal3.F3g Crec P q) γ b.k : ℕ) : ℝ) + 101730 * ((aFg Crec P q b.k : ℕ) : ℝ)) := by
      have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this ⊢; linarith
    refine ⟨?_, ?_⟩
    · rw [htg]; linarith
    · rw [htg]; linarith
  have hsepb : ((padK (QXFinal3.F3g Crec P q) γ b.k : ℕ) : ℤ) + 101730 * aFg Crec P q b.k <
      (FPar.ofReg (QXFinal3.F3g Crec P q).par).sep (aFg Crec P q b.k) := by
    have h := sep_geg (Crec := Crec) (P := P) (q := q) (aFg Crec P q b.k) (aF_posg b.k)
    have := aF_posg (Crec := Crec) (P := P) (q := q) b.k
    omega
  have G' : GeoHyp c.hist x.2.t (aFg Crec P q) (FPar.ofReg (QXFinal3.F3g Crec P q).par).sep := hcH ▸ G
  have hb' : LiveAt c.hist x.2.t b := hcH ▸ hb
  have hmin' : ∀ P', LiveAt c.hist x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := hcH ▸ hmin
  have hroom : ∀ b' ∈ c.hist, b'.k < b.k → padK (QXFinal3.F3g Crec P q) γ b'.k + 216 * aFg Crec P q b'.k +
      4096 * aFg Crec P q b.k ≤ padK (QXFinal3.F3g Crec P q) γ b.k :=
    fun b' _ hk => padRoom_F3g (Crec := Crec) (P := P) (q := q) (γ := γ) hk

  exact safe_of_minLive (QXFinal3.F3g Crec P q) γ G' rfl rfl hsepb hR hfree hb' hmin' hroom

end QAWide
