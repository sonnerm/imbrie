import imbrie.QRL6G
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCLinkF3
import imbrie.QRL6
import imbrie.QPClsWin
import imbrie.QRL6C

/-! # QRM7W7XA · cut-aware exposure: `ShOX`

Round of 2026-12-09 (W7 cut-aware invariant). New file. `ShOX c e p q σ` is `QRL6.ShO` with the extra
requirement `c m = false` at every `note m` on the path. `w7x_tag`: the positioned rows of a labeling of `e`
under a plan with cut `c` are `ShOX c` occurrences (the merge of `QRL6C.shE_of_tagP` and `shO_of_shE`).
`w7x_tagPF`: a non-root entry of a term of `ltYCx` sits at `[0,0] ++ q` with `ShOX (cut) rootE [] q σ`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QRM7

open QPBXTCLink QRL6 QPClsWin QRL6C

variable {L : ℕ}

/-! ## 1. The cut-aware occurrences -/

mutual
inductive ShOX (c : Note L → Bool) : CEx L → List ℕ → List ℕ → SInfo L → Prop
  | note {m : Note L} {e : CEx L} {p q : List ℕ} {σ : SInfo L} :
      c m = false → ShOX c e p q σ → ShOX c (.note m e) p q σ
  | conj {T : Op L} {e : CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShOX c e p q σ → ShOX c (.conj T e) p q σ
  | pinch {e : CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShOX c e (p ++ [0]) q σ → ShOX c (.pinch e) p q σ
  | offd {e : CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShOX c e (p ++ [0]) q σ → ShOX c (.offd e) p q σ
  | seed {cf : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShOX c s (p ++ [0]) q σ → ShOX c (.word cf s n sh) p q σ
  | gens {cf : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShOGX c (List.ofFn sh) (p ++ [1]) q σ → ShOX c (.word cf s n sh) p q σ
inductive ShOGX (c : Note L → Bool) : List (CEx L) → List ℕ → List ℕ → SInfo L → Prop
  | here {σ : SInfo L} {cf : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {p : List ℕ} :
      ShOGX c (.shell σ cf κ0 prin n nums cs :: rest) p p σ
  | prin {σ : SInfo L} {cf : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ' : SInfo L} :
      ShOX c prin (p ++ [0]) q σ' → ShOGX c (.shell σ cf κ0 prin n nums cs :: rest) p q σ'
  | conns {σ : SInfo L} {cf : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ' : SInfo L} :
      ShOCX c (List.ofFn cs) (p ++ [1]) q σ' → ShOGX c (.shell σ cf κ0 prin n nums cs :: rest) p q σ'
  | rest {e : CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ' : SInfo L} :
      ShOGX c rest (p ++ [2]) q σ' → ShOGX c (e :: rest) p q σ'
inductive ShOCX (c : Note L → Bool) : List (CEx L) → List ℕ → List ℕ → SInfo L → Prop
  | head {e : CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ : SInfo L} :
      ShOX c e (p ++ [0]) q σ → ShOCX c (e :: rest) p q σ
  | rest {e : CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ : SInfo L} :
      ShOCX c rest (p ++ [1]) q σ → ShOCX c (e :: rest) p q σ
end

/-- Occurrence positions extend the placement (all three families). -/
theorem w7x_prefix {c : Note L → Bool} {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShOX c e p q σ) :
    p <+: q :=
  @ShOX.rec L c (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q)
    (fun _ _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (List.prefix_refl _) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ h

theorem w7x_prefixG {c : Note L → Bool} {l : List (CEx L)} {p q : List ℕ} {σ : SInfo L}
    (h : ShOGX c l p q σ) : p <+: q :=
  @ShOGX.rec L c (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q)
    (fun _ _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (List.prefix_refl _) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ h

theorem w7x_prefixC {c : Note L → Bool} {l : List (CEx L)} {p q : List ℕ} {σ : SInfo L}
    (h : ShOCX c l p q σ) : p <+: q :=
  @ShOCX.rec L c (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q)
    (fun _ _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (List.prefix_refl _) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ h

/-- **Translation invariance** of the occurrences (the placement is a common prefix). -/
theorem w7x_shift {c : Note L → Bool} {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShOX c e p q σ) :
    ∀ r p' : List ℕ, p = r ++ p' → ∃ q', q = r ++ q' ∧ ShOX c e p' q' σ :=
  @ShOX.rec L c
    (fun e p q σ _ => ∀ r p' : List ℕ, p = r ++ p' → ∃ q', q = r ++ q' ∧ ShOX c e p' q' σ)
    (fun l p q σ _ => ∀ r p' : List ℕ, p = r ++ p' → ∃ q', q = r ++ q' ∧ ShOGX c l p' q' σ)
    (fun l p q σ _ => ∀ r p' : List ℕ, p = r ++ p' → ∃ q', q = r ++ q' ∧ ShOCX c l p' q' σ)
    (fun hc _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r p' hp; exact ⟨q', h1, ShOX.note hc h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r p' hp; exact ⟨q', h1, ShOX.conj h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOX.pinch h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOX.offd h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOX.seed h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [1]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOX.gens h2⟩)
    (fun r p' hp => ⟨p', hp, ShOGX.here⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOGX.prin h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [1]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOGX.conns h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [2]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOGX.rest h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOCX.head h2⟩)
    (fun _ ih r p' hp => by
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [1]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, ShOCX.rest h2⟩)
    _ _ _ _ h

/-! ## 2. Chains -/

theorem w7x_shOCX_ofFn {c : Note L → Bool} {q : List ℕ} {σ : SInfo L} :
    ∀ {n : ℕ} (f : Fin n → CEx L) (k : Fin n) (p : List ℕ),
    ShOX c (f k) (p ++ (List.replicate k.val 1 ++ [0])) q σ → ShOCX c (List.ofFn f) p q σ
  | 0, _, k, _, _ => k.elim0
  | n + 1, f, k, p, h => by
      rw [List.ofFn_succ]
      refine Fin.cases (motive := fun k => ShOX c (f k) (p ++ (List.replicate k.val 1 ++ [0])) q σ →
        ShOCX c (f 0 :: List.ofFn fun i : Fin n => f i.succ) p q σ) ?_ ?_ k h
      · intro h0; exact .head (by simpa using h0)
      · intro i hi
        refine .rest (w7x_shOCX_ofFn (fun i : Fin n => f i.succ) i (p ++ [1]) ?_)
        simpa [List.replicate_succ, List.append_assoc] using hi

theorem w7x_shOGX_ofFn {c : Note L → Bool} {q : List ℕ} {σ : SInfo L} :
    ∀ {n : ℕ} (f : Fin n → CEx L) (k : Fin n) (p : List ℕ),
    (∀ rest, ShOGX c (f k :: rest) (p ++ List.replicate k.val 2) q σ) → ShOGX c (List.ofFn f) p q σ
  | 0, _, k, _, _ => k.elim0
  | n + 1, f, k, p, h => by
      rw [List.ofFn_succ]
      refine Fin.cases (motive := fun k => (∀ rest, ShOGX c (f k :: rest) (p ++ List.replicate k.val 2) q σ) →
        ShOGX c (f 0 :: List.ofFn fun i : Fin n => f i.succ) p q σ) ?_ ?_ k h
      · intro h0; simpa using h0 (List.ofFn fun i : Fin n => f i.succ)
      · intro i hi
        refine .rest (w7x_shOGX_ofFn (fun i : Fin n => f i.succ) i (p ++ [2]) fun rest => ?_)
        simpa [List.replicate_succ, List.append_assoc] using hi rest

/-! ## 3. The positioned rows of a labeling are `ShOX` occurrences -/

theorem w7x_tag (pl : PlanC L) (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ (e : CEx L) (τ : CLEx L), τ ∈ labelingsC pl e → ∀ (p : List ℕ) (x : List ℕ × SInfo L × KRow),
      x ∈ tagP plusAt val τ p →
      (CS e → ShOX pl.cut e p x.1 x.2.1) ∧ (CSh e → ∀ rest, ShOGX pl.cut (e :: rest) p x.1 x.2.1)
  | .tex _, τ, hτ, p, x, hx => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [tagP] at hx
  | .leaf _ _, τ, hτ, p, x, hx => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [tagP] at hx
  | .res _ _ _ _ _, τ, hτ, p, x, hx => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [tagP] at hx
  | .pinch e, τ, hτ, p, x, hx => by
      obtain ⟨a, ha, hxa⟩ := tagP_un_item (by intro _ _ _ _ _ h; cases h) hτ hx
      refine ⟨fun hc => ?_, fun hc => by cases hc⟩
      cases hc with
      | pinch h => exact ShOX.pinch ((w7x_tag pl plusAt val e a ha _ x hxa).1 h)
  | .offd e, τ, hτ, p, x, hx => by
      obtain ⟨a, ha, hxa⟩ := tagP_un_item (by intro _ _ _ _ _ h; cases h) hτ hx
      refine ⟨fun hc => ?_, fun hc => by cases hc⟩
      cases hc with
      | offd h => exact ShOX.offd ((w7x_tag pl plusAt val e a ha _ x hxa).1 h)
  | .conj T e, τ, hτ, p, x, hx => by
      obtain ⟨a, ha, hxa⟩ := tagP_un_item (by intro _ _ _ _ _ h; cases h) hτ hx
      refine ⟨fun hc => ?_, fun hc => by cases hc⟩
      cases hc with
      | conj h =>
        have := (w7x_tag pl plusAt val e a ha _ x hxa).1 h
        simp only [ukOff, List.append_nil] at this
        exact ShOX.conj this
  | .note m e, τ, hτ, p, x, hx => by
      unfold labelingsC at hτ
      split_ifs at hτ with hc
      · simp only [List.mem_singleton] at hτ; subst hτ; simp [tagP] at hx
      · obtain ⟨a, ha, hxa⟩ := tagP_un_item (by intro _ _ _ _ _ h; cases h) hτ hx
        refine ⟨fun hs => ?_, fun hs => by cases hs⟩
        cases hs with
        | note h =>
          have := (w7x_tag pl plusAt val e a ha _ x hxa).1 h
          simp only [ukOff, List.append_nil] at this
          exact ShOX.note (by simpa using hc) this
  | .word cf s m sh, τ, hτ, p, x, hx => by
      obtain ⟨w0, a0, z, z', as, -, ha0, -, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      simp only [tagP, List.mem_append] at hx
      refine ⟨fun hc => ?_, fun hc => by cases hc⟩
      cases hc with
      | word hs hsh =>
        rcases hx with hx | hx
        · exact ShOX.seed ((w7x_tag pl plusAt val s a0 ha0 _ x hx).1 hs)
        · obtain ⟨k, hk⟩ := mem_flatten_ofFn hx
          refine ShOX.gens (w7x_shOGX_ofFn _ k _ fun rest => ?_)
          have := (w7x_tag pl plusAt val (sh k) (as k) (has k) _ x hk).2 (hsh k) rest
          simpa [List.append_assoc] using this
  | .shell σ cf κ0 pr n nums cs, τ, hτ, p, x, hx => by
      obtain ⟨w0, a0, z, z', as, -, ha0, -, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      simp only [tagP, List.mem_append, List.mem_map] at hx
      refine ⟨fun hc => (by cases hc), fun hc rest => ?_⟩
      cases hc with
      | shell hp hcs =>
        rcases hx with (hx | ⟨h, -, rfl⟩) | hx
        · exact ShOGX.prin ((w7x_tag pl plusAt val pr a0 ha0 _ x hx).1 hp)
        · exact ShOGX.here
        · obtain ⟨k, hk⟩ := mem_flatten_ofFn hx
          refine ShOGX.conns (w7x_shOCX_ofFn _ k _ ?_)
          have := (w7x_tag pl plusAt val (cs k) (as k) (has k) _ x hk).1 (hcs k)
          simpa [List.append_assoc] using this

/-! ## 4. The entries of a term of `ltYCx` -/

/-- **TREE-LINK, term side, cut-aware**: a non-root positioned row of a term of `ltYCx` sits at `[0,0] ++ q`
with `ShOX (cut) rootE [] q σ`: no note on the path is cut. -/
theorem w7x_tagPF {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) {x : List ℕ × SInfo L × KRow} (hx : x ∈ tagPF F γ ω τ)
    (hr : rootInfo τ ≠ some x.2.1) :
    ∃ q, x.1 = [0, 0] ++ q ∧ ShOX (cut L ω j i t) (rootE F γ L ω j i) [] q x.2.1 := by
  have hτ' : τ ∈ labelingsC (stdPlanC (cut L ω j i t))
      (QPBXTC.rootC (F.Pr γ ω) j (texCAt F γ ω L j) (texAt F γ ω L j) 1 i t) := hτ
  unfold QPBXTC.rootC at hτ'
  obtain ⟨w0, a0, z, z', as, -, ha0, -, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ'
  have hx' := hx
  simp only [tagPF, tagP, List.mem_append, List.mem_map] at hx'
  rcases hx' with (hx' | ⟨h, -, rfl⟩) | hx'
  · have h1 := (w7x_tag (stdPlanC (cut L ω j i t)) _ _ _ _ ha0 _ x hx').1
      (CS.offd (QRL6G.rootShape F γ L ω j i))
    cases h1 with
    | offd h2 =>
      obtain ⟨q', hq1, hq2⟩ := w7x_shift h2 [0, 0] [] (by simp)
      exact ⟨q', hq1, hq2⟩
  · exact absurd rfl hr
  · exfalso
    obtain ⟨k, hk⟩ := mem_flatten_ofFn hx'
    have h1 := (w7x_tag (stdPlanC (cut L ω j i t)) _ _ _ _ (has k) _ x hk).1 CS.tex
    cases h1

end QRM7
