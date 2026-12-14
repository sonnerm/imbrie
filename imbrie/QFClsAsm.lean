import imbrie.QFClsAsmPure
import imbrie.QFClsR3S

/-! # QFClsAsm · cls round 3: the assembly `QFClsR3S.AsmStmt` (worker `QFClsAsm`)

`SeesQuietStmt → TailOrGroup15` at `F3g`, `cutYO (2/3)`, `zsQ₀`. Paper proof: `QF_CLS_log_r3.md` §3.1.
The pure finite-set step is `QFClsAsmPure.tails_pure` (re-exported here as `QFClsAsm.tails_pure`); the rest is the
composition of `QFClsB1.nodeSpan2_F3g`, `QFClsAudit1.piS_mono`, `QFClsAct.actProj`, `QFClsW9.side15`,
`QFClsB0.act_nonempty_of_rowsAt`, `QFClsRA.rootActIn_F3g`, `QRM7.rootIvStmt_F3g`. New file; nothing existing edited. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QFClsAsm

open PP PX.FH CLEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QRM7 QFClsTrS

/-- Re-export of the pure lemma (frozen statement of the round-3 brief). -/
alias tails_pure := QFClsAsmPure.tails_pure

/-- **The assembly (frozen statement `QFClsR3S.AsmStmt`).** -/
theorem asm (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) : QFClsR3S.AsmStmt Crec P := by
  intro γ hγ hSQ L ω j i t hf τ hτ hne0
  obtain ⟨S, pt, hS, hx⟩ := hSQ L ω j i t hf τ hτ hne0
  refine ⟨S, pt, hS, ?_⟩
  intro x hxm hr hz hps hg ⟨h, hh, hthin⟩ hfoot
  -- the tagged entry `(x.1, h)`
  have hxh : (x.1, h) ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := by
    obtain ⟨y, hy, hyh⟩ := List.mem_map.mp hh
    obtain ⟨hyt, hyx⟩ := List.mem_filter.mp hy
    have hyx' : y.1 = x.1 := of_decide_eq_true hyx
    have : (x.1, h) = y := Prod.ext hyx'.symm hyh.symm
    rw [this]
    exact hyt
  have hne' : (act h).Nonempty :=
    QFClsB0.act_nonempty_of_rowsAt (Crec := Crec) P QUConst.qStar hγ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ hne0 x hxm h hh
  rcases hx (x.1, h) hxh hr hz hps hg hthin hfoot hne' with hgrp | ⟨hsees, q, hq, hL, hR⟩
  · exact Or.inr (Or.inr hgrp)
  · obtain ⟨a, ha, b, hb, hanr, hbnr, hab, hpa, hpb, hspan⟩ :=
      QFClsB1.nodeSpan2_F3g (Crec := Crec) P hγ L ω j i t hf τ hτ x hxm hr hz hg q hq
    -- activity of the row lies in the footprint
    have hfa : ∀ z ∈ act h, FootN x.1 z := by
      intro z hz'
      obtain ⟨y, hy, hyh⟩ := List.mem_map.mp hh
      obtain ⟨hyt, hyx⟩ := List.mem_filter.mp hy
      have hyx' : y.1 = x.1 := of_decide_eq_true hyx
      rw [← hyh] at hz'
      rw [← hyx']
      exact foot_of_act hyt hz'
    have hm1 : (act h).min' hne' ∈ act h := Finset.min'_mem _ hne'
    have hm2 : (act h).max' hne' ∈ act h := Finset.max'_mem _ hne'
    have hle : (act h).min' hne' ≤ (act h).max' hne' := Finset.min'_le _ _ hm2
    have hmono := QFClsAudit1.piS_mono (St (F3g Crec P QUConst.qStar) γ ω L j)
      (repF (F3g Crec P QUConst.qStar) γ L ω j i) hle (hfoot _ (hfa _ hm2))
    have hact := QFClsAct.actProj (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ x hxm h hh hthin _ hm1 _ hm2 hle
    have hside := QFClsW9.side15 hspan hmono hact
    have hs3 := QRM7.s_F3g (Crec := Crec) P γ
    have hzr : ∀ c ∈ zcells (F3g Crec P QUConst.qStar) γ L ω j i (q ++ [0]),
        projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) c ∈ projRoot (F3g Crec P QUConst.qStar) γ L ω j i := by
      intro c hc
      unfold zcells at hc
      obtain ⟨l, hl, hcl⟩ := Finset.mem_biUnion.mp hc
      unfold projRoot QUY1Tree.rootCells
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨l, QUY1Tree.below_sub _ _ hl, hcl⟩)
    have hhull : ∀ z ∈ act h, ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1
        (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) z) :=
      fun z hz' => ⟨z, z, hfa z hz', hfa z hz', le_refl _, le_refl _⟩
    -- the hull is convex
    have hHconv : ∀ u v w, ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 u →
        ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 w → u ≤ v → v ≤ w →
        ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 v := by
      rintro u v w ⟨x₁, -, hx₁, -, hu, -⟩ ⟨-, x₂, -, hx₂, -, hw⟩ huv hvw
      exact ⟨x₁, x₂, hx₁, hx₂, le_trans hu huv, le_trans hvw hw⟩
    have hAR := QFClsRA.rootActIn_F3g (Crec := Crec) P QUConst.qStar hγ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ hne0
    have hRiv := QRM7.rootIvStmt_F3g (Crec := Crec) hγ L ω j i t hf
    obtain ⟨u₀, hu₀H, hu₀R, hu₀⟩ := hsees
    have hpab : projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a ≤
        projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b := projC_mono _ hab
    have hn0 : 0 < x.1.grade := by omega
    -- natural-number form of the side alternative
    have hside' :
        3 * x.1.grade ≤ 15 * (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
            (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne') -
              projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a) ∨
        3 * x.1.grade ≤ 15 * (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b -
            piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
              (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne')) := by
      rcases hside with k | k
      · left
        have : ((3 * x.1.grade : ℕ) : ℝ) ≤ ((15 * (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
            (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne') -
              projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a) : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
      · right
        have : ((3 * x.1.grade : ℕ) : ℝ) ≤ ((15 * (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b -
            piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
              (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne')) : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
    have hP := QFClsAsmPure.tails_pure
      (rootActP (F3g Crec P QUConst.qStar) γ L ω j i τ)
      (projRoot (F3g Crec P QUConst.qStar) γ L ω j i)
      (ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1)
      hHconv hAR hRiv x.1.grade
      (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a)
      (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b)
      (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne'))
      (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne'))
      (hzr a ha) (hzr b hb) hpa hpb (hhull _ hm1) (hhull _ hm2) hmono hpab hspan hn0 hside'
      (hL a ha hanr) (hR b hb hbnr) u₀ hu₀H hu₀R hu₀
    rcases hP with ⟨p, e, hp, hpR, heR, hpe, hpA, hgap, hlen⟩ | ⟨e, r, hr', heR, hrR, her, hrA, hgap, hlen⟩
    · refine Or.inl ⟨p, e, hp, hpR, heR, hpe, hpA, hgap, ?_⟩
      rw [hs3]
      have : ((3 * x.1.grade : ℕ) : ℝ) ≤ ((15 * (e - p) : ℕ) : ℝ) := by exact_mod_cast hlen
      push_cast at this ⊢
      linarith
    · refine Or.inr (Or.inl ⟨e, r, hr', heR, hrR, her, hrA, hgap, ?_⟩)
      rw [hs3]
      have : ((3 * x.1.grade : ℕ) : ℝ) ≤ ((15 * (r - e) : ℕ) : ℝ) := by exact_mod_cast hlen
      push_cast at this ⊢
      linarith

end QFClsAsm
