import imbrie.QRYCDist
import imbrie.PPDefs
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QXFinal3
import imbrie.QPGeoFzDef
import imbrie.QPPiv9bSafe

/-! # QRYCDistLam · L3 `guardLam_F3g` (guards of the local history are laminar)

Log: `QR_YC_log.md` §L3. New file. Generic lemma from `LAdm` plus `2 gl(a) ≤ sep(a)`, then F3g. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover QXFinal3

namespace QRYCDist

open PP PX.FH QPGeoFz QPPiv9b

theorem persist (a : ℕ → ℕ) (l : Hist) : ∀ (x : CC) (C : Iv), C ∈ x.cells →
    ∃ C' ∈ (applyRecs a x l).cells, C.Sub C' := by
  induction l with
  | nil => intro x C hC; exact ⟨C, hC, ⟨le_refl _, le_refl _⟩⟩
  | cons r l ih =>
    intro x C hC
    unfold applyRecs at *
    simp only [List.foldl_cons]
    by_cases h : C.Sub r.S
    · obtain ⟨C', h1, h2⟩ := ih (commitCC (a r.k) x r.B r.S) r.S (by simp [commitCC])
      exact ⟨C', h1, ⟨h2.1.trans h.1, h.2.trans h2.2⟩⟩
    · obtain ⟨C', h1, h2⟩ := ih (commitCC (a r.k) x r.B r.S) C (by simp [commitCC, hC, h])
      exact ⟨C', h1, h2⟩

theorem contain (a : ℕ → ℕ) (l : Hist) : ∀ (x : CC) (r : BirthRec), r ∈ l →
    ∃ C ∈ (applyRecs a x l).cells, r.S.Sub C := by
  induction l with
  | nil => intro x r hr; simp at hr
  | cons r0 l ih =>
    intro x r hr
    unfold applyRecs at *
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with h | h
    · subst h
      exact persist a l _ r.S (by simp [commitCC]) |>.imp fun C hC => hC
    · exact ih _ r h

theorem pw_or {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y ∨ R y x := by
  induction h with
  | nil => simp at hx
  | cons hh _ ih =>
    rename_i z l'
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (hh _ hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (hh _ hx')
      · exact ih hx' hy'

theorem meets_of_gS {Q Q' : BirthRec} (h : ¬ Disjoint (gS Q) (gS Q')) : Q.S.Meets Q'.S := by
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨z, h1, h2⟩ := h
  simp only [gS, Finset.mem_Icc] at h1 h2
  exact ⟨by omega, by omega⟩

theorem sub_gS {Q Q' : BirthRec} (h : Q.S.Sub Q'.S) : gS Q ⊆ gS Q' := by
  intro z hz
  simp only [gS, Finset.mem_Icc] at hz ⊢
  have := h.1; have := h.2
  omega

theorem guardLam_of_ladm {F : FPar} {hard : ℕ → Iv → Bool} {Qi : Iv} {H : Hist}
    (hL : LAdm F hard Qi H) (hsp : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k)) :
    ∀ Q ∈ H, ∀ Q' ∈ H, ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' ∨ gS Q' ⊆ gS Q := by
  -- the strict-clock case
  have key : ∀ Q ∈ H, ∀ Q' ∈ H, Q.k < Q'.k → ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' := by
    intro Q hQ Q' hQ' hk hd
    have hm := meets_of_gS hd
    have hb : Q ∈ H.before Q'.k := by simp [Hist.before, hQ, hk]
    obtain ⟨C, hC, hsub⟩ := contain F.a (H.before Q'.k) CC.empty Q hb
    have hU := hL.cells Q' hQ'
    have hCm : C.Meets Q'.S := ⟨by have := hsub.1; have := hm.1; omega, by have := hsub.2; have := hm.2; omega⟩
    have hCs := hU C hC hCm
    exact sub_gS ⟨by have := hsub.1; have := hCs.1; omega, by have := hsub.2; have := hCs.2; omega⟩
  intro Q hQ Q' hQ' hd
  rcases lt_trichotomy Q.k Q'.k with h | h | h
  · exact Or.inl (key Q hQ Q' hQ' h hd)
  · by_cases hq : Q = Q'
    · subst hq; exact Or.inl (fun _ hz => hz)
    · exfalso
      have hm := meets_of_gS hd
      have g1 := hL.glen Q hQ
      have g2 := hL.glen Q' hQ'
      have hb1 := hL.BS Q hQ
      have hb2 := hL.BS Q' hQ'
      have hs := hsp Q.k
      have hs' : F.sep (F.a Q.k) < Q.B.gap Q'.B ∨ F.sep (F.a Q'.k) < Q'.B.gap Q.B := by
        rcases pw_or hL.sep hQ hQ' hq with h1 | h1
        · exact Or.inl (h1 h)
        · exact Or.inr (h1 h.symm)
      rw [← h] at g2
      have hl1 := len_eq Q.S
      have hl2 := len_eq Q'.S
      have hn : Near ((F.gl (F.a Q.k) + F.gl (F.a Q.k) : ℕ) : ℤ) Q.B Q'.B := by
        have := Q.B.le; have := Q'.B.le
        have := hb1.1; have := hb1.2; have := hb2.1; have := hb2.2
        have := hm.1; have := hm.2
        unfold Near
        push_cast
        omega
      have hg := gap_le_of_near hn (by positivity)
      have hg' : (Q'.B.gap Q.B : ℤ) ≤ ((F.gl (F.a Q.k) + F.gl (F.a Q.k) : ℕ) : ℤ) := by
        have hn' : Near ((F.gl (F.a Q.k) + F.gl (F.a Q.k) : ℕ) : ℤ) Q'.B Q.B := ⟨hn.2, hn.1⟩
        exact gap_le_of_near hn' (by positivity)
      rcases hs' with h1 | h1
      · omega
      · rw [← h] at h1; omega
  · exact Or.inr (key Q' hQ' Q hQ h (fun hd' => hd hd'.symm))

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

theorem guardLam_F3g (hγ : (F3g Crec P q).InRange γ) : QRYCDist.GuardLam (F3g Crec P q) γ := by
  intro L ω j i hω Q hQ Q' hQ' hd
  have hL := ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j (key (F3g Crec P q) γ ω L j i)
  refine guardLam_of_ladm hL ?_ Q hQ Q' hQ' hd
  intro k
  have e2 : ⌊(216 : ℝ) * ((QRYC.aFg Crec P q k : ℕ) : ℝ)⌋₊ = 216 * QRYC.aFg Crec P q k := by
    rw [show (216 : ℝ) * ((QRYC.aFg Crec P q k : ℕ) : ℝ) = ((216 * QRYC.aFg Crec P q k : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have h := QRYC.sep_geg (Crec := Crec) (P := P) (q := q) (QRYC.aFg Crec P q k) (QRYC.aF_posg (Crec := Crec) k)
  have h3 := QRYC.aF_posg (Crec := Crec) (P := P) (q := q) k
  have e : (FPar.ofReg (F3g Crec P q).par).gl (QRYC.aFg Crec P q k) = 216 * QRYC.aFg Crec P q k := by
    show ⌊(F3g Crec P q).par.G * ((QRYC.aFg Crec P q k : ℕ) : ℝ)⌋₊ = _
    rw [QRYC.F3_Gg]; exact e2
  have hh : 2 * (FPar.ofReg (F3g Crec P q).par).gl (QRYC.aFg Crec P q k) ≤
      (FPar.ofReg (F3g Crec P q).par).sep (QRYC.aFg Crec P q k) := by omega
  exact hh

end F3g

end QRYCDist
