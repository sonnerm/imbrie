import imbrie.QPBXTCFiber
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXLabEnc

/-! # QPBXLabInjDec · the decoder of pass 1 of `toTermO`

At one root every labeling has the same tree and the same slot sites; pass 1 of the two-pass flow
(`QPBXLab.flO`) records, per labelled slot, the entry port, the orientation marker `mkO` and the exit
port. Reading it against the running label (which is the same for two labelings once the earlier
slots agree) gives the label pair of the slot (`slotO_inj`), the spine (`spineO_inj`), and by induction
on the monomial the whole labeling (`flO_inj`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXW QPT2Cat QPT2Code QPBXT
open QPBXLab QPBXTCFiber

namespace QPBXLabInj

variable {L : ℕ}

/-! ## 1. Shapes of pass 1 -/

theorem portOf_ne_mkO (c : ℤ) (ch : Finset ℤ) : portOf c ch ≠ mkO := by
  unfold portOf mkO
  split_ifs with h
  · intro hh
    simp only [Flow.port.injEq] at hh
    have := hh.2
    simp [List.ofFn_succ] at this
  · simp

theorem slotO_fst (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotO c r W T T' inner rows).1 =
      [portOf c (chargeOf r W (if adjO r W T T' then T' else T)),
        .node ((if h : W.Nonempty then W.min' h else c) - c) .word
          ((if adjO r W T T' then [mkO] else []) ++
            (inner (if h : W.Nonempty then W.min' h else c)
              (flipSet r (chargeOf r W (if adjO r W T T' then T' else T)))).1 ++
            [portOf (if h : W.Nonempty then W.min' h else c)
              (chargeOf (inner (if h : W.Nonempty then W.min' h else c)
                (flipSet r (chargeOf r W (if adjO r W T T' then T' else T)))).2.2 W
                (if adjO r W T T' then T else T'))])
          (if adjO r W T T' then [] else rows (if h : W.Nonempty then W.min' h else c))] := rfl

theorem slotO_snd_snd (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotO c r W T T' inner rows).2.2 =
      flipSet (inner (if h : W.Nonempty then W.min' h else c)
          (flipSet r (chargeOf r W (if adjO r W T T' then T' else T)))).2.2
        (chargeOf (inner (if h : W.Nonempty then W.min' h else c)
          (flipSet r (chargeOf r W (if adjO r W T T' then T' else T)))).2.2 W
          (if adjO r W T T' then T else T')) := rfl

theorem slotO_fst_length (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotO c r W T T' inner rows).1.length = 2 := by
  rw [slotO_fst]; rfl

theorem slotO_snd_length (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotO c r W T T' inner rows).2.1.length = 2 := rfl

theorem slotO_noMk (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    mkO ∉ (slotO c r W T T' inner rows).1 := by
  rw [slotO_fst]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨fun h => portOf_ne_mkO _ _ h.symm, fun h => by simp [mkO] at h⟩

theorem spineO_fst_length_snd {m : ℕ}
    (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool) :
    (spineO g a ks p r).1.length = (spineO g a ks p r).2.1.length := by
  cases ks <;> rfl

theorem spineO_noMk {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool) :
    mkO ∉ (spineO g a ks p r).1 := by
  cases ks with
  | nil => simp [spineO]
  | cons k ks => simp [spineO, mkO]

/-! ## 2. Decoding one slot -/

theorem slot_eq_aux (d : ℤ) (p1 p1' p2 p2' : Flow) (mk mk' k1 k1' : List Flow)
    (rows rows' : List (ℕ × ℤ × ℕ))
    (hn : mkO ∉ k1) (hn' : mkO ∉ k1') (hmk : mk = [] ∨ mk = [mkO])
    (hmk' : mk' = [] ∨ mk' = [mkO])
    (h : [p1, Flow.node d .word (mk ++ k1 ++ [p2]) rows] =
      [p1', Flow.node d .word (mk' ++ k1' ++ [p2']) rows']) :
    p1 = p1' ∧ mk = mk' ∧ k1 = k1' ∧ p2 = p2' := by
  have hp := (List.cons.inj h).1
  have hnode := (List.cons.inj (List.cons.inj h).2).1
  have hk := (Flow.node.inj hnode).2.2.1
  obtain ⟨h1, h2⟩ := List.append_inj' hk rfl
  have h2' : p2 = p2' := by simpa using h2
  have hm : mk = mk' ∧ k1 = k1' := by
    rcases hmk with rfl | rfl <;> rcases hmk' with rfl | rfl
    · exact ⟨rfl, by simpa using h1⟩
    · exfalso
      simp only [List.nil_append, List.singleton_append] at h1
      rw [h1] at hn
      exact hn List.mem_cons_self
    · exfalso
      simp only [List.nil_append, List.singleton_append] at h1
      rw [← h1] at hn'
      exact hn' List.mem_cons_self
    · exact ⟨rfl, by simpa using h1⟩
  exact ⟨hp, hm.1, hm.2, h2'⟩

theorem slotO_inj (c : ℤ) (r : ℤ → Bool) (W T T' U U' : Finset ℤ)
    (hT : T ⊆ W) (hT' : T' ⊆ W) (hU : U ⊆ W) (hU' : U' ⊆ W)
    (inner inner' : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (rows rows' : ℤ → List (ℕ × ℤ × ℕ)) (Q : Prop)
    (hn : ∀ c r, mkO ∉ (inner c r).1) (hn' : ∀ c r, mkO ∉ (inner' c r).1)
    (hI : ∀ c r, (inner c r).1 = (inner' c r).1 → Q ∧ (inner c r).2.2 = (inner' c r).2.2)
    (h : (slotO c r W T T' inner rows).1 = (slotO c r W U U' inner' rows').1) :
    T = U ∧ T' = U' ∧ Q ∧
      (slotO c r W T T' inner rows).2.2 = (slotO c r W U U' inner' rows').2.2 := by
  rw [slotO_fst, slotO_fst] at h
  obtain ⟨hp, hmk, hk, hp2⟩ := slot_eq_aux _ _ _ _ _ _ _ _ _ _ _ (hn _ _) (hn' _ _)
    (by cases adjO r W T T' <;> simp) (by cases adjO r W U U' <;> simp) h
  have ho : adjO r W T T' = adjO r W U U' := by
    revert hmk
    cases adjO r W T T' <;> cases adjO r W U U' <;> simp
  have hsub : ∀ (o : Bool) (X Y : Finset ℤ), X ⊆ W → Y ⊆ W → (if o then X else Y) ⊆ W := by
    intro o X Y hX hY; cases o <;> simpa
  rw [slotO_snd_snd, slotO_snd_snd]
  generalize (if h : W.Nonempty then W.min' h else c) = c' at hk hp2 ⊢
  have hA := eq_of_chargeOf r W _ _ (hsub _ _ _ hT' hT) (hsub _ _ _ hU' hU) (portOf_inj c hp)
  have hBs := hsub (adjO r W T T') T T' hT hT'
  rw [← ho] at hk hp2 hA ⊢
  rw [hA] at hk hp2 ⊢
  obtain ⟨hQ, hrun⟩ := hI _ _ hk
  rw [← hrun] at hp2 ⊢
  have hBs' := hsub (adjO r W T T') U U' hU hU'
  have hB := eq_of_chargeOf _ W _ _ hBs hBs' (portOf_inj c' hp2)
  rw [← hB]
  refine ⟨?_, ?_, hQ, rfl⟩
  all_goals revert hA hB
  all_goals cases adjO r W T T'
  all_goals simp
  all_goals intro h1 _
  all_goals simp [h1]

/-! ## 3. Decoding a spine -/

theorem spineO_inj {m : ℕ}
    (g g' : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (Q : Fin m → Prop)
    (hg : ∀ k c r, (g k c r).1.length = 2) (hg' : ∀ k c r, (g' k c r).1.length = 2)
    (hI : ∀ k c r, (g k c r).1 = (g' k c r).1 → Q k ∧ (g k c r).2.2 = (g' k c r).2.2) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      (spineO g a ks p r).1 = (spineO g' a ks p r).1 →
        (∀ k ∈ ks, Q k) ∧ (spineO g a ks p r).2.2 = (spineO g' a ks p r).2.2 := by
  intro ks
  induction ks with
  | nil => intro p r _; simp [spineO]
  | cons k ks ih =>
    intro p r h
    simp only [spineO] at h ⊢
    have hnode := (List.cons.inj h).1
    have hk := (Flow.node.inj hnode).2.2.1
    obtain ⟨h1, h2⟩ := List.append_inj hk ((hg k _ _).trans (hg' k _ _).symm)
    obtain ⟨hQ, hrun⟩ := hI k _ _ h1
    rw [hrun] at h2 ⊢
    obtain ⟨hq, hr⟩ := ih _ _ h2
    refine ⟨?_, hr⟩
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact hQ
    · exact hq k' hk'

section Enc
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

theorem flO_noMk : ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool), mkO ∉ (flO plusAt val keep τ c r).1
  | .opq _, c, r => by simp [flO]
  | .un k S z z' a, c, r => by
      simp only [flO]
      exact slotO_noMk _ _ _ _ _ _ _
  | .word _ S0 z0 z0' a0 m S z z' as, c, r => by
      simp only [flO, List.mem_append, not_or]
      exact ⟨slotO_noMk _ _ _ _ _ _ _, spineO_noMk _ _ _ _ _⟩

theorem flO_len : ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
    (flO plusAt val keep τ c r).1.length = (flO plusAt val keep τ c r).2.1.length
  | .opq _, c, r => by simp [flO]
  | .un k S z z' a, c, r => by
      simp only [flO]
      rw [slotO_fst_length, slotO_snd_length]
  | .word _ S0 z0 z0' a0 m S z z' as, c, r => by
      simp only [flO, List.length_append]
      rw [slotO_fst_length, slotO_snd_length, spineO_fst_length_snd]

theorem slotO_run_congr (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner inner' : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (rows rows' : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c r, (inner c r).2.2 = (inner' c r).2.2) :
    (slotO c r W T T' inner rows).2.2 = (slotO c r W T T' inner' rows').2.2 := by
  rw [slotO_snd_snd, slotO_snd_snd, h]

theorem spineO_run_congr {m : ℕ}
    (g g' : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (hg : ∀ k c r, (g k c r).2.2 = (g' k c r).2.2) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      (spineO g a ks p r).2.2 = (spineO g' a ks p r).2.2 := by
  intro ks
  induction ks with
  | nil => intro p r; rfl
  | cons k ks ih =>
    intro p r
    simp only [spineO]
    rw [hg, ih]

/-- The running label of `flO` does not depend on the row selector. -/
theorem flO_run_keep (keep' : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      (flO plusAt val keep τ c r).2.2 = (flO plusAt val keep' τ c r).2.2
  | .opq _, c, r => rfl
  | .un k S z z' a, c, r => by
      simp only [flO]
      exact slotO_run_congr _ _ _ _ _ _ _ _ _ (fun c r => flO_run_keep keep' a c r)
  | .word _ S0 z0 z0' a0 m S z z' as, c, r => by
      simp only [flO]
      have hx0 := slotO_run_congr c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flO plusAt val keep a0 c' r') (fun c' r' => flO plusAt val keep' a0 c' r')
        (fun _ => []) (fun _ => []) (fun c r => flO_run_keep keep' a0 c r)
      rw [hx0]
      exact spineO_run_congr _ _ _ (fun k c r => slotO_run_congr _ _ _ _ _ _ _ _ _
        (fun c r => flO_run_keep keep' (as k) c r)) _ _ _

/-- Decoding a unary slot of `flO`. -/
theorem flO_un_inj (keep' : SInfo L → KRow → Bool) (k : UKind L) (S : Finset (Fin L))
    (z z' u u' : Config L) (a b : LEx L) (Q : Prop)
    (hz : z ∈ labs S) (hz' : z' ∈ labs S) (hu : u ∈ labs S) (hu' : u' ∈ labs S)
    (hI : ∀ c r, (flO plusAt val keep a c r).1 = (flO plusAt val keep' b c r).1 →
      Q ∧ (flO plusAt val keep a c r).2.2 = (flO plusAt val keep' b c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (flO plusAt val keep (.un k S z z' a) c r).1 =
      (flO plusAt val keep' (.un k S u u' b) c r).1) :
    z = u ∧ z' = u' ∧ Q ∧
      (flO plusAt val keep (.un k S z z' a) c r).2.2 =
        (flO plusAt val keep' (.un k S u u' b) c r).2.2 := by
  simp only [flO] at h ⊢
  obtain ⟨e1, e2, hQ, hr⟩ := slotO_inj c r (img S) _ _ _ _ (tgt_sub _ _ _) (tgt_sub _ _ _)
    (tgt_sub _ _ _) (tgt_sub _ _ _) _ _ _ _ Q (fun c r => flO_noMk plusAt val keep a c r)
    (fun c r => flO_noMk plusAt val keep' b c r) hI h
  exact ⟨tgt_inj S _ _ _ hz hu e1, tgt_inj S _ _ _ hz' hu' e2, hQ, hr⟩

/-- Decoding a word of `flO`: seed slot, then the colleague slots (the sort order is the same on both
sides, since the anchors read only the slot sites and the anchors of the children). -/
theorem flO_word_inj (keep' : SInfo L → KRow → Bool) (c0 : ℝ) (S0 : Finset (Fin L))
    (z0 z0' u0 u0' : Config L) (a0 b0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L))
    (z z' u u' : Fin m → Config L) (as bs : Fin m → LEx L) (Q0 : Prop) (Q : Fin m → Prop)
    (hz0 : z0 ∈ labs S0) (hz0' : z0' ∈ labs S0) (hu0 : u0 ∈ labs S0) (hu0' : u0' ∈ labs S0)
    (hz : ∀ k, z k ∈ labs (S k)) (hz' : ∀ k, z' k ∈ labs (S k))
    (hu : ∀ k, u k ∈ labs (S k)) (hu' : ∀ k, u' k ∈ labs (S k))
    (hanch : ∀ k, QPBXW3.anch (as k) = QPBXW3.anch (bs k))
    (hI0 : ∀ c r, (flO plusAt val keep a0 c r).1 = (flO plusAt val keep' b0 c r).1 →
      Q0 ∧ (flO plusAt val keep a0 c r).2.2 = (flO plusAt val keep' b0 c r).2.2)
    (hIk : ∀ k c r, (flO plusAt val keep (as k) c r).1 = (flO plusAt val keep' (bs k) c r).1 →
      Q k ∧ (flO plusAt val keep (as k) c r).2.2 = (flO plusAt val keep' (bs k) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (flO plusAt val keep (.word c0 S0 z0 z0' a0 m S z z' as) c r).1 =
      (flO plusAt val keep' (.word c0 S0 u0 u0' b0 m S u u' bs) c r).1) :
    z0 = u0 ∧ z0' = u0' ∧ Q0 ∧ z = u ∧ z' = u' ∧ ∀ k, Q k := by
  simp only [flO, hanch] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [slotO_fst_length, slotO_fst_length])
  obtain ⟨e1, e2, hQ0, hr0⟩ := slotO_inj c r (img S0) _ _ _ _ (tgt_sub _ _ _) (tgt_sub _ _ _)
    (tgt_sub _ _ _) (tgt_sub _ _ _) _ _ _ _ Q0 (fun c r => flO_noMk plusAt val keep a0 c r)
    (fun c r => flO_noMk plusAt val keep' b0 c r) hI0 h1
  rw [← hr0] at h2
  have key := spineO_inj _ _ _ (fun k => z k = u k ∧ z' k = u' k ∧ Q k)
    (fun k c r => slotO_fst_length _ _ _ _ _ _ _) (fun k c r => slotO_fst_length _ _ _ _ _ _ _)
    (fun k c' r' hh => by
      obtain ⟨e1, e2, hQ, hr⟩ := slotO_inj c' r' (img (S k)) _ _ _ _ (tgt_sub _ _ _) (tgt_sub _ _ _)
        (tgt_sub _ _ _) (tgt_sub _ _ _) _ _ _ _ (Q k)
        (fun c r => flO_noMk plusAt val keep (as k) c r)
        (fun c r => flO_noMk plusAt val keep' (bs k) c r) (hIk k) hh
      exact ⟨⟨tgt_inj _ _ _ _ (hz k) (hu k) e1, tgt_inj _ _ _ _ (hz' k) (hu' k) e2, hQ⟩, hr⟩)
    _ _ _ h2
  have hk : ∀ k, z k = u k ∧ z' k = u' k ∧ Q k := fun k =>
    key.1 k (List.mem_mergeSort.2 (List.mem_finRange k))
  exact ⟨tgt_inj _ _ _ _ hz0 hu0 e1, tgt_inj _ _ _ _ hz0' hu0' e2, hQ0,
    funext fun k => (hk k).1, funext fun k => (hk k).2.1, fun k => (hk k).2.2⟩

end Enc

end QPBXLabInj
