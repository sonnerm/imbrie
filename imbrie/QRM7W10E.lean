import imbrie.QRM7W5c
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin

/-! # QRM7W10E · M7 W10: the packing of the assignment components (after repair (R))

Log: `QR_M7_CORESR_log.md` §4. New file; no existing file edited.

`w10_pack_F3g`: at a capped shell (unit box), any family `S` of cores of `csW` that are pairwise not in one
assignment component satisfies, for every `m`,
`#{b ∈ S : 2^m ≤ tg b} · 10^16 · 2^{(13/10) m} ≤ 145410 · n`.

Proof: the left ends of `S ∪ {b*}` lie in the `HistSpanR` window (`histSpanR_F3g`, `C_R = 145410`). Two cores of
`S` are not nested (nested quantum intervals give overlapping guards, `Lk`, hence one component), and no core
of `S` is nested in `b*` (repair (R), `mem_coresW`); `b*` has the largest tag. So by the dichotomy
(`w5b_dich_F3g`) all pairs of `S_m ∪ {b*}` are at gap `> A (2^m)^p`, and `w5b_pack` counts them, with `b*`
using the `+1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover QPBXTC QXFinal3

namespace QRM7

open PX.FH QPBXTCCertYC QPBXTCCls QPClsWin

/-- Nested quantum intervals give overlapping guards (`K_A ≥ 0`). -/
theorem w10e_lk_of_sub {cs : List BirthRec} {KA : ℝ} (hKA : 0 ≤ KA) (tg : BirthRec → ℕ) {b b' : BirthRec}
    (hb : b ∈ cs) (hb' : b' ∈ cs) (hs : b.B.Sub b'.B) : Lk cs KA tg b b' := by
  refine ⟨hb, hb', b.B.lo, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ KA * tg b := mul_nonneg hKA (Nat.cast_nonneg _)
    have h2 : (b.B.lo : ℝ) ≤ b.B.hi := by exact_mod_cast b.B.le
    exact ⟨by linarith, by linarith⟩
  · have h1 : (0 : ℝ) ≤ KA * tg b' := mul_nonneg hKA (Nat.cast_nonneg _)
    have h2 : (b.B.lo : ℝ) ≤ b.B.hi := by exact_mod_cast b.B.le
    have h3 : (b'.B.lo : ℝ) ≤ b.B.lo := by exact_mod_cast hs.1
    have h4 : (b.B.hi : ℝ) ≤ b'.B.hi := by exact_mod_cast hs.2
    exact ⟨by linarith, by linarith⟩

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

theorem w10e_tg_mono {b b' : BirthRec} (h : b.k ≤ b'.k) :
    tgF (F3g Crec P QUConst.qStar) γ b ≤ tgF (F3g Crec P QUConst.qStar) γ b' := by
  have e : ∀ c : BirthRec, tgF (F3g Crec P QUConst.qStar) γ c = QRYC.aFg Crec P QUConst.qStar c.k := fun _ => rfl
  rw [e, e]
  by_contra hc
  rcases (show b.k + 1 < b'.k + 1 ∨ b.k = b'.k by omega) with hlt | heq
  · have := I1Geom.a_strictMono (F3g Crec P QUConst.qStar).par hlt
    exact hc (by show (F3g Crec P QUConst.qStar).par.a (b.k + 1) ≤ (F3g Crec P QUConst.qStar).par.a (b'.k + 1); omega)
  · rw [heq] at hc; exact hc le_rfl

/-- **The packing of the assignment components at F3g.** -/
theorem w10_pack_F3g (hγ : (F3g Crec P QUConst.qStar).InRange γ) {KA : ℝ} (hKA : 0 ≤ KA) {L : ℕ}
    {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) (τ : CLEx L) (S : Finset BirthRec)
    (hS : ∀ b ∈ S, b ∈ csW (F3g Crec P QUConst.qStar) γ ω j i τ)
    (hC : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' →
      ¬ Conn (csW (F3g Crec P QUConst.qStar) γ ω j i τ) KA (tgF (F3g Crec P QUConst.qStar) γ) b b')
    (m : ℕ) :
    ((S.filter fun b => 2 ^ m ≤ tgF (F3g Crec P QUConst.qStar) γ b).card : ℝ) *
        (10 ^ 16 * (2 : ℝ) ^ ((13 / 10 : ℝ) * m)) ≤
      145410 * grade (F3g Crec P QUConst.qStar) γ ω L j i := by
  set T := S.filter fun b => 2 ^ m ≤ (tgF (F3g Crec P QUConst.qStar) γ) b with hT
  have hn0 : (0 : ℝ) ≤ grade (F3g Crec P QUConst.qStar) γ ω L j i := Nat.cast_nonneg _
  rcases T.eq_empty_or_nonempty with hTe | ⟨b0, hb0⟩
  · rw [hTe]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  -- `b*` exists
  have hb0cs : b0 ∈ (csW (F3g Crec P QUConst.qStar) γ ω j i τ) := hS b0 (Finset.mem_filter.mp hb0).1
  obtain ⟨bs, hbs⟩ : ∃ bs, bstar (histF (F3g Crec P QUConst.qStar) γ L ω j i) (rootInfo τ) (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ) = some bs := by
    have hsel : b0 ∈ selCores (histF (F3g Crec P QUConst.qStar) γ L ω j i) (rootInfo τ) (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ) := by
      obtain ⟨h1, h2, -, -⟩ := mem_coresW.mp hb0cs
      exact List.mem_filter.mpr ⟨h1, decide_eq_true h2⟩
    unfold bstar
    cases hA : (selCores (histF (F3g Crec P QUConst.qStar) γ L ω j i) (rootInfo τ) (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ)).argmax (·.k) with
    | none => rw [List.argmax_eq_none] at hA; rw [hA] at hsel; simp at hsel
    | some b => exact ⟨b, rfl⟩
  have hbsH : bs ∈ histF (F3g Crec P QUConst.qStar) γ L ω j i := (List.mem_filter.mp (bstar_mem hbs)).1
  have hω := hf.1
  have hdich := w5b_dich_F3g hγ hω L j i
  have hp : (F3g Crec P QUConst.qStar).par.p = 13 / 10 := rfl
  have hA : (F3g Crec P QUConst.qStar).par.A = 10 ^ 16 := rfl
  -- separation of the members of `T` from each other and from `b*`
  have hg_lo : ∀ b ∈ T, (10 ^ 16 : ℝ) * (2 : ℝ) ^ ((13 / 10 : ℝ) * m) ≤ (F3g Crec P QUConst.qStar).par.A * ((tgF (F3g Crec P QUConst.qStar) γ) b : ℝ) ^ (F3g Crec P QUConst.qStar).par.p := by
    intro b hb
    rw [hA, hp]
    have h2 : ((2 ^ m : ℕ) : ℝ) ≤ ((tgF (F3g Crec P QUConst.qStar) γ) b : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hb).2
    have e : (2 : ℝ) ^ ((13 / 10 : ℝ) * m) = ((2 ^ m : ℕ) : ℝ) ^ (13 / 10 : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num)]
      push_cast
      rw [Real.rpow_natCast]
    rw [e]
    have : ((2 ^ m : ℕ) : ℝ) ^ (13 / 10 : ℝ) ≤ ((tgF (F3g Crec P QUConst.qStar) γ) b : ℝ) ^ (13 / 10 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by norm_num)
    nlinarith
  have hsep : ∀ b ∈ T, ∀ b' ∈ T, b ≠ b' →
      (10 ^ 16 : ℝ) * (2 : ℝ) ^ ((13 / 10 : ℝ) * m) < |((b.B.lo : ℤ) : ℝ) - (b'.B.lo : ℤ)| := by
    intro b hb b' hb' hne
    have hbc := hS b (Finset.mem_filter.mp hb).1
    have hbc' := hS b' (Finset.mem_filter.mp hb').1
    have hbH := (mem_coresW.mp hbc).1
    have hbH' := (mem_coresW.mp hbc').1
    have hnc := hC b (Finset.mem_filter.mp hb).1 b' (Finset.mem_filter.mp hb').1 hne
    have hgl := w5b_gap_le b.B b'.B
    have hgl' : ((b.B.gap b'.B : ℕ) : ℝ) ≤ |((b.B.lo : ℤ) : ℝ) - (b'.B.lo : ℤ)| := by
      have : (((b.B.gap b'.B : ℕ) : ℤ) : ℝ) ≤ ((|b.B.lo - b'.B.lo| : ℤ) : ℝ) := by exact_mod_cast hgl
      push_cast at this; exact this
    rcases le_total ((tgF (F3g Crec P QUConst.qStar) γ) b) ((tgF (F3g Crec P QUConst.qStar) γ) b') with hle | hle
    · rcases hdich b hbH b' hbH' hne hle with hs | hg
      · exact absurd (Relation.EqvGen.rel _ _ (w10e_lk_of_sub hKA (tgF (F3g Crec P QUConst.qStar) γ) hbc hbc' hs)) hnc
      · have := hg_lo b hb; linarith
    · rcases hdich b' hbH' b hbH (Ne.symm hne) hle with hs | hg
      · exact absurd (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (w10e_lk_of_sub hKA (tgF (F3g Crec P QUConst.qStar) γ) hbc' hbc hs))) hnc
      · have := hg_lo b' hb'
        have e : (b'.B.gap b.B : ℕ) = b.B.gap b'.B := ((PP.gap_spec b'.B b.B).2.2.2)
        rw [e] at hg; linarith
  have hsepS : ∀ b ∈ T, (10 ^ 16 : ℝ) * (2 : ℝ) ^ ((13 / 10 : ℝ) * m) <
      |((b.B.lo : ℤ) : ℝ) - (bs.B.lo : ℤ)| := by
    intro b hb
    have hbc := hS b (Finset.mem_filter.mp hb).1
    obtain ⟨hbH, hsel, hne, hR⟩ := mem_coresW.mp hbc
    have hne' : b ≠ bs := fun h => hne (h ▸ hbs)
    have hsel' : b ∈ selCores (histF (F3g Crec P QUConst.qStar) γ L ω j i) (rootInfo τ) (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ) :=
      List.mem_filter.mpr ⟨hbH, decide_eq_true hsel⟩
    have hle : (tgF (F3g Crec P QUConst.qStar) γ) b ≤ (tgF (F3g Crec P QUConst.qStar) γ) bs := w10e_tg_mono (bstar_max hbs hsel')
    have hgl := w5b_gap_le b.B bs.B
    have hgl' : ((b.B.gap bs.B : ℕ) : ℝ) ≤ |((b.B.lo : ℤ) : ℝ) - (bs.B.lo : ℤ)| := by
      have : (((b.B.gap bs.B : ℕ) : ℤ) : ℝ) ≤ ((|b.B.lo - bs.B.lo| : ℤ) : ℝ) := by exact_mod_cast hgl
      push_cast at this; exact this
    rcases hdich b hbH bs hbsH hne' hle with hs | hg
    · exact absurd hs (hR bs hbs)
    · have := hg_lo b hb; linarith
  -- the point set
  have hbsT : bs ∉ T := by
    intro h
    exact (mem_coresW.mp (hS bs (Finset.mem_filter.mp h).1)).2.2.1 hbs
  set G := insert bs T with hG
  have hpos : (0 : ℝ) < 10 ^ 16 * (2 : ℝ) ^ ((13 / 10 : ℝ) * m) := by positivity
  -- pairwise separation on `G`
  have hsepG : ∀ b ∈ G, ∀ b' ∈ G, b ≠ b' →
      (10 ^ 16 : ℝ) * (2 : ℝ) ^ ((13 / 10 : ℝ) * m) < |((b.B.lo : ℤ) : ℝ) - (b'.B.lo : ℤ)| := by
    intro b hb b' hb' hne
    rcases Finset.mem_insert.mp hb with e1 | h1 <;> rcases Finset.mem_insert.mp hb' with e2 | h2
    · exact absurd (e1.trans e2.symm) hne
    · rw [e1, abs_sub_comm]; exact hsepS b' h2
    · rw [e2]; exact hsepS b h1
    · exact hsep b h1 b' h2 hne
  have hinj : Set.InjOn (fun b : BirthRec => b.B.lo) G := by
    intro b hb b' hb' he
    by_contra hne
    have := hsepG b (Finset.mem_coe.mp hb) b' (Finset.mem_coe.mp hb') hne
    simp only at he
    rw [he, sub_self, abs_zero] at this
    linarith
  obtain ⟨lo0, R', hR0, hR', hspan⟩ := histSpanR_F3g (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ L ω j i t hf
  have hpack := w5b_pack hpos (by linarith : lo0 ≤ lo0 + R') (G.image fun b => b.B.lo)
    (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      have hbH : b ∈ histF (F3g Crec P QUConst.qStar) γ L ω j i := by
        rcases Finset.mem_insert.mp hb with e1 | h1
        · rw [e1]; exact hbsH
        · exact (mem_coresW.mp (hS b (Finset.mem_filter.mp h1).1)).1
      exact hspan b hbH)
    (by
      intro x hx y hy hxy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hy
      have hne : b ≠ b' := fun h => hxy (h ▸ rfl)
      exact hsepG b hb b' hb' hne)
  rw [Finset.card_image_of_injOn hinj, hG, Finset.card_insert_of_notMem hbsT] at hpack
  push_cast at hpack
  have h1 : (T.card : ℝ) ≤ R' / (10 ^ 16 * (2 : ℝ) ^ ((13 / 10 : ℝ) * m)) := by
    have : lo0 + R' - lo0 = R' := by ring
    rw [this] at hpack; linarith
  rw [le_div_iff₀ hpos] at h1
  linarith

end F3g

end QRM7
