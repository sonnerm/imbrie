import imbrie.QPBXBitsGeo
import imbrie.QPBXMEx
import imbrie.QPBXRec
import imbrie.QPBXTermsCRun
import imbrie.QPT2Cover
import imbrie.QULeftMech
import imbrie.QUGCbBase
import imbrie.QPBXTCCresFin

/-! # QPBXBitsInv · BITS-RUN, the run invariant of the site geometry (package BITS-INV)

Round QA (2026-12-08), package **BITS-INV**; log `QP_BITSINV_log.md`.

The three frozen geometric statements of `QPBXBitsGeo` are proved at `F3` with the scale
`ρ = 21` (`R c = 2^{21 + c}`), and with them BITS-RUN at `YRuleF3CO` closes with no residual.

* §1 `GeoC` is monotone in the container (`geoC_mono`).
* §§2–4 **The geometry of one shell** (`shell_facts`): the largest window `σ.S` of a shell `t` of a
  principal `i` lies in the physical interval `I(Σ_t)` of its shell booking `Σ_t = tBook i t`
  (`winS_sub_tBook`, the argument of `QLWin.winIn_of_admQ` without the container `K`); `I(Σ_t)` is
  an interval of sites (`I1MSupp.tBook_booking`) with `|I(Σ_t)| ≤ C_ph p_t` (W6, `Accepted`).
* §5 **The run invariant** (`InvE`, `inv_texCW`): every ordinary record, atom and pending record of
  every state of the run has `GeoC R Λ` with `Λ` the integer image of the physical interval of its
  booking (base, for pending records). Start: notes over leaves. Pass: a word's creation note `m`
  has `m.ext = I(wBook)` (`I(ext)` for `q`-words and (ZN) words), each colleague's window lies in
  `I(Σ_t) ⊆ m.ext`, its container is `I(Σ_t)`; the seed's container `I(Σ_s)` sits inside the
  word's. Step: bookings are rebooked, `I(Σ) ⊆ I(rebook Σ)` (`Partition.phys_subset_rebook`).
  The only state-local input is `ShHyp` (§4 at every accepted shell of the state before the pass).
* §§6–8 At `F3`: `p_t < b_k + 2a_k` (`tGrade_lt_sel`), `C_ph = 183`, `a = aT ≤ 2^{k+6}`, so
  `|I(Σ_t)| < 2^{k+16}`; the root offset `|min σ.S − (lo e + 1)| < 2^{22 + j}` from `key_lo`,
  `phys_sub_ctxG`, `ctx_run` and `reach_le_par`. Headlines **`rootWin_F3`**, **`rootOff_F3`**,
  **`geoRun_F3`**, **`bitsRun_F3O`** (`BitsRunStmtC (YRuleF3CO γ) Kb`, every `Kb ≥ 7217`) and
  **`bitsRun_F3O_45000`** (the field form of `QPBXLab.bx_nowLab`'s `hBR`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPT2Cover QPBXT QPBXTC QPBXBitsGeo

namespace QPBXBitsInv

variable {L : ℕ}

/-! ## 1. Monotonicity of `GeoC` in the container -/

section Mono
variable {R : ℕ → ℕ}

mutual
theorem geoC_mono : ∀ {Λ Λ' : Finset ℤ} {e : CEx L}, GeoC R Λ e → Λ ⊆ Λ' → GeoC R Λ' e
  | _, _, _, .tex, _ => .tex
  | _, _, _, .leaf, _ => .leaf
  | _, _, _, .res, _ => .res
  | _, _, _, .pinch h, hs => .pinch (geoC_mono h hs)
  | _, _, _, .offd h, hs => .offd (geoC_mono h hs)
  | _, _, _, .conj h, hs => .conj (geoC_mono h hs)
  | _, _, _, .note h, hs => .note (geoC_mono h hs)
  | _, _, _, .word h hc, hs => .word (geoC_mono h hs) (geoCG_mono hc hs)
theorem geoCG_mono : ∀ {m : Note L} {Λ Λ' : Finset ℤ} {l : List (CEx L)}, GeoCG R m Λ l →
    Λ ⊆ Λ' → GeoCG R m Λ' l
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons Λ'' h1 h2 h3 h4 h5 h6 h7, hs =>
      .cons Λ'' h1 h2 (hs h3) h4 h5 h6 (geoCG_mono h7 hs)
end

/-- Colleague lists, entry by entry. -/
theorem geoCG_of_forall {m : Note L} {Λ : Finset ℤ} :
    ∀ {l : List (CEx L)}, (∀ e ∈ l, GeoCG R m Λ [e]) → GeoCG R m Λ l
  | [], _ => .nil
  | e :: l, h => by
      have h1 := h e (by simp)
      have h2 : GeoCG R m Λ l := geoCG_of_forall fun e' he' => h e' (List.mem_cons_of_mem _ he')
      cases h1 with
      | cons Λ' a1 a2 a3 a4 a5 a6 _ => exact .cons Λ' a1 a2 a3 a4 a5 a6 h2

/-- Connector lists, entry by entry. -/
theorem geoCC_of_forall {Λ : Finset ℤ} :
    ∀ {l : List (CEx L)}, (∀ e ∈ l, GeoC R Λ e) → GeoCC R Λ l
  | [], _ => .nil
  | e :: l, h => .cons (h e (by simp)) (geoCC_of_forall fun e' he' => h e' (List.mem_cons_of_mem _ he'))

end Mono

/-! ## 2. Sites -/

theorem img_mono {S T : Finset (Fin L)} (h : S ⊆ T) : img S ⊆ img T := fun x hx => by
  obtain ⟨s, hs, rfl⟩ := mem_img'.1 hx
  exact mem_img'.2 ⟨s, h hs, rfl⟩

theorem smin_mem_img {S : Finset (Fin L)} (h : S.Nonempty) : smin S ∈ img S := smin_mem h

/-- Two sites of an interval of `≤ N` sites are at distance `< N`. -/
theorem dist_lt_of_interval {K : Finset (Fin L)} (hK : PKOutputs.IsInterval K) {N : ℕ}
    (hN : K.card ≤ N) {z z' : ℤ} (hz : z ∈ img K) (hz' : z' ∈ img K) : |z - z'| < N := by
  obtain ⟨a, ha, rfl⟩ := mem_img'.1 hz
  obtain ⟨b, hb, rfl⟩ := mem_img'.1 hz'
  clear hz hz'
  wlog hab : a ≤ b generalizing a b
  · have := this b hb a ha (le_of_lt (not_le.1 hab))
    rwa [abs_sub_comm]
  have hsub : Finset.Icc a b ⊆ K := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
    exact hK a b x ha hb h1 h2
  have hc := Finset.card_le_card hsub
  rw [Fin.card_Icc] at hc
  have hab' : (a : ℕ) ≤ (b : ℕ) := hab
  rw [abs_sub_comm, abs_of_nonneg (by omega)]
  omega

/-- The hull of a nonempty part of an interval of `≤ N` sites is `≤ N`. -/
theorem hull_le_of_interval {K S : Finset (Fin L)} (hK : PKOutputs.IsInterval K) {N : ℕ}
    (hN : K.card ≤ N) (hS : S.Nonempty) (hSK : S ⊆ K) : QPBXFlow.hullLen (img S) ≤ N := by
  have h1 := hullLen_eq hS
  have hmax : smax S ∈ img S := by rw [smax_eq hS]; exact Finset.max'_mem _ _
  have h2 := dist_lt_of_interval hK hN (img_mono hSK hmax) (img_mono hSK (smin_mem hS))
  have h3 : smin S ≤ smax S := by
    rw [smin_eq hS, smax_eq hS]; exact Finset.min'_le_max' _ _
  rw [abs_of_nonneg (by omega)] at h2
  omega

/-! ## 3. The window of a shell lies in its shell booking -/

section Win
variable {X : State L} {i : X.ord.idx}

theorem atom_sub_tBook {t : ShellIx X.aIdx} {j : X.aIdx} (hj : j ∈ t.conns) :
    (X.atom j).book ⊆ Weak.tBook X i t := by
  unfold Weak.tBook
  rw [I1MSupp.foldr_union_eq]
  exact (Finset.subset_biUnion_of_mem (fun j => (X.atom j).book) (List.mem_toFinset.2 hj)).trans
    Finset.subset_union_right

/-- Left of the principal: a connector reaching `l + 1` cells left covers those cells. -/
theorem left_mem (hpos : ∀ j, (X.atom j).IsPos → X.part.IsBooking (X.atom j).book)
    {j : X.aIdx} {l : ℕ} (hcn : j ∈ Weak.conn X i) (h : I1RPShell.RL X i j l) (c : Fin X.part.n)
    (h1 : PX.lo (X.ord.entry i).book ≤ c.val + (l + 1)) (h2 : c.val < PX.lo (X.ord.entry i).book) :
    c ∈ (X.atom j).book := by
  obtain ⟨i0, hi0, heq⟩ := h
  obtain ⟨hp, i2, hi2, hlh2⟩ := (I1RPShell.mem_conn _ _ _).1 hcn
  exact (hpos j hp).2 i0 i2 c hi0 hi2 (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))

/-- Right of the principal. -/
theorem right_mem (hpos : ∀ j, (X.atom j).IsPos → X.part.IsBooking (X.atom j).book)
    {j : X.aIdx} {r : ℕ} (hcn : j ∈ Weak.conn X i) (h : I1RPShell.RR X i j r) (c : Fin X.part.n)
    (h1 : c.val ≤ PX.hi (X.ord.entry i).book + (r + 1)) (h2 : PX.hi (X.ord.entry i).book < c.val) :
    c ∈ (X.atom j).book := by
  obtain ⟨i0, hi0, heq⟩ := h
  obtain ⟨hp, i2, hi2, hlh2⟩ := (I1RPShell.mem_conn _ _ _).1 hcn
  exact (hpos j hp).2 i2 i0 c hi2 hi0 (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))

/-- **The largest window of a shell lies in the physical interval of its shell booking** (the
argument of `QLWin.winIn_of_admQ`, with `K = I(Σ_t)`). -/
theorem winS_sub_tBook (hbk : X.part.IsBooking (X.ord.entry i).book)
    (hpos : ∀ j, (X.atom j).IsPos → X.part.IsBooking (X.atom j).book) {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) :
    QLWin.winS X.part (X.ord.entry i).book (QLWin.dl t) (QLWin.dr t) ⊆
      X.part.phys (Weak.tBook X i t) := by
  have hA := (I1RPShell.mem_shells_iff X i t).1 ht
  intro s hs
  rw [QLWin.mem_winS] at hs
  rw [X.part.mem_phys]
  set c := X.part.cellOf s
  obtain ⟨hs1, hs2⟩ := hs
  -- the three regions
  have hmid : PX.lo (X.ord.entry i).book ≤ c.val → c.val ≤ PX.hi (X.ord.entry i).book →
      c ∈ Weak.tBook X i t := fun h1 h2 =>
    Finset.subset_union_left (I1RPShell.mem_of_lohi hbk ⟨h1, h2⟩)
  have hL : ∀ (j : X.aIdx) (l : ℕ), j ∈ t.conns → j ∈ Weak.conn X i → I1RPShell.RL X i j l →
      PX.lo (X.ord.entry i).book ≤ c.val + (l + 1) → c.val < PX.lo (X.ord.entry i).book →
      c ∈ Weak.tBook X i t := fun j l hj hcn hrl h1 h2 =>
    atom_sub_tBook hj (left_mem hpos hcn hrl c h1 h2)
  have hR : ∀ (j : X.aIdx) (r : ℕ), j ∈ t.conns → j ∈ Weak.conn X i → I1RPShell.RR X i j r →
      c.val ≤ PX.hi (X.ord.entry i).book + (r + 1) → PX.hi (X.ord.entry i).book < c.val →
      c ∈ Weak.tBook X i t := fun j r hj hcn hrr h1 h2 =>
    atom_sub_tBook hj (right_mem hpos hcn hrr c h1 h2)
  cases t with
  | base =>
      simp only [QLWin.dl, QLWin.dr, add_zero] at hs1 hs2
      exact hmid hs1 hs2
  | oneL l j =>
      simp only [QLWin.dl, QLWin.dr, add_zero] at hs1 hs2
      by_cases h1 : PX.lo (X.ord.entry i).book ≤ c.val
      · exact hmid h1 hs2
      · exact hL j l (by simp [ShellIx.conns]) hA.1 hA.2 hs1 (by omega)
  | oneR r j =>
      simp only [QLWin.dl, QLWin.dr, add_zero] at hs1 hs2
      by_cases h2 : c.val ≤ PX.hi (X.ord.entry i).book
      · exact hmid hs1 h2
      · exact hR j r (by simp [ShellIx.conns]) hA.1 hA.2 hs2 (by omega)
  | mixD l r j =>
      simp only [QLWin.dl, QLWin.dr] at hs1 hs2
      by_cases h1 : PX.lo (X.ord.entry i).book ≤ c.val
      · by_cases h2 : c.val ≤ PX.hi (X.ord.entry i).book
        · exact hmid h1 h2
        · exact hR j r (by simp [ShellIx.conns]) hA.1 hA.2.2 hs2 (by omega)
      · exact hL j l (by simp [ShellIx.conns]) hA.1 hA.2.1 hs1 (by omega)
  | mixBC l r j k =>
      simp only [QLWin.dl, QLWin.dr] at hs1 hs2
      by_cases h1 : PX.lo (X.ord.entry i).book ≤ c.val
      · by_cases h2 : c.val ≤ PX.hi (X.ord.entry i).book
        · exact hmid h1 h2
        · exact hR j r (by simp [ShellIx.conns]) hA.1.1 hA.2.1 hs2 (by omega)
      · exact hL k l (by simp [ShellIx.conns]) hA.1.2 hA.2.2 hs1 (by omega)
  | mixBE l r j k =>
      simp only [QLWin.dl, QLWin.dr] at hs1 hs2
      by_cases h1 : PX.lo (X.ord.entry i).book ≤ c.val
      · by_cases h2 : c.val ≤ PX.hi (X.ord.entry i).book
        · exact hmid h1 h2
        · exact hR j r (by simp [ShellIx.conns]) hA.1.1 hA.2.1 hs2 (by omega)
      · exact hL k l (by simp [ShellIx.conns]) hA.1.2 hA.2.2 hs1 (by omega)

/-- The principal's booking lies in the largest window. -/
theorem phys_sub_winS (t : ShellIx X.aIdx) :
    X.part.phys (X.ord.entry i).book ⊆
      QLWin.winS X.part (X.ord.entry i).book (QLWin.dl t) (QLWin.dr t) :=
  (phys_sub_winS00 _ _).trans (winS_mono (Nat.zero_le _) (Nat.zero_le _))

end Win

/-! ## 4. The geometry of one shell -/

/-- **The facts of one shell** `(i, t)` of a state with a booked principal: `ShOK` at the clock `k`
(`j ≤ k`), the window inside `I(Σ_t)`, and every site of `I(Σ_t)` within `N` of the window's least
site, when `|I(Σ_t)| ≤ N ≤ R k`. -/
theorem shell_facts (P : Params) (j : ℕ) (Y : GState L) {i : Y.st.ord.idx}
    {t : ShellIx Y.st.aIdx} (hbk : Y.st.part.IsBooking (Y.st.ord.entry i).book)
    (hpos : ∀ a, (Y.st.atom a).IsPos → Y.st.part.IsBooking (Y.st.atom a).book)
    (ht : t ∈ Weak.shells Y.st i) {R : ℕ → ℕ} {k N : ℕ} (hjk : j ≤ k)
    (hN : (Y.st.part.phys (Weak.tBook Y.st i t)).card ≤ N) (hNR : N ≤ R k) :
    ShOK R k (sinfo P j Y i t) ∧ (sinfo P j Y i t).S ⊆ Y.st.part.phys (Weak.tBook Y.st i t) ∧
      Y.st.part.phys (Y.st.ord.entry i).book ⊆ (sinfo P j Y i t).S ∧
      ∀ z ∈ img (Y.st.part.phys (Weak.tBook Y.st i t)), |z - smin (sinfo P j Y i t).S| < N := by
  have hsub : (sinfo P j Y i t).S ⊆ Y.st.part.phys (Weak.tBook Y.st i t) :=
    winS_sub_tBook hbk hpos ht
  have hbS : Y.st.part.phys (Y.st.ord.entry i).book ⊆ (sinfo P j Y i t).S := phys_sub_winS t
  have hne0 : (QLWin.winS Y.st.part (Y.st.ord.entry i).book 0 0).Nonempty :=
    (Y.st.part.phys_nonempty hbk.1).mono (phys_sub_winS00 _ _)
  obtain ⟨hne, hrows⟩ := sinfo_rows P j Y i t hne0
  have hTB : Y.st.part.IsBooking (Weak.tBook Y.st i t) :=
    I1MSupp.tBook_booking hbk (fun a ha => (hpos a ha).2) ht
  have hI := Y.st.part.phys_interval hTB
  refine ⟨⟨hne, ?_, hrows, hjk, (hull_le_of_interval hI hN hne hsub).trans hNR⟩, hsub, hbS,
    fun z hz => dist_lt_of_interval hI hN hz (img_mono hsub (smin_mem hne))⟩
  simpa [QPBXT.sinfo] using QPBXTCSel.depths_length_le t

/-! ## 5. The run invariant -/

section Inv
variable {R : ℕ → ℕ}

/-- **The invariant of the connector-exposing expressions of a state**: every ordinary record and
atom has the geometry `GeoC` with container the physical interval of its booking; every pending
record with container the physical interval of its base. -/
structure InvE {Y : GState L} (e : CExP Y) (R : ℕ → ℕ) : Prop where
  ord : ∀ i, GeoC R (img (Y.st.part.phys (Y.st.ord.entry i).book)) (e.ord i)
  pend : ∀ q, GeoC R (img (Y.st.part.phys (Y.st.pend.entry q).base)) (e.pend q)
  atom : ∀ a, GeoC R (img (Y.st.part.phys (Y.st.atom a).book)) (e.atom a)

/-- **The state-local input of the pass at the run index `j`**: every accepted shell of the state
has `ShOK` at the state's clock, its window inside `I(Σ_t)`, and `I(Σ_t)` within `R k` of the
window's least site. -/
def ShHyp (R : ℕ → ℕ) (P : Params) (j : ℕ) (Y : GState L) : Prop :=
  ∀ x : Weak.AccIx P Y.st, ShOK R Y.st.k (sinfo P j Y x.1.1 x.1.2) ∧
    (sinfo P j Y x.1.1 x.1.2).S ⊆ Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2) ∧
    ∀ z ∈ img (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)),
      |z - smin (sinfo P j Y x.1.1 x.1.2).S| < R Y.st.k

theorem inv_start (Y : GState L) : InvE (CExP.start Y) R :=
  ⟨fun _ => .note .leaf, fun _ => .note .leaf, fun _ => .note .leaf⟩

section Pass
variable {P : Params} {j : ℕ} {Y : GState L} {e : CExP Y}

/-- **A colleague shell** under a creation note of clock `k` and extent `⊇ I(Σ_t)`. -/
theorem geo_shell (hS : ShHyp R P j Y) (h : InvE e R) {m : Note L} (hk : m.k = Y.st.k)
    (x : Weak.AccIx P Y.st) (hext : Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2) ⊆ m.ext)
    {Λ : Finset ℤ} (hΛ : img (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)) ⊆ Λ) :
    GeoCG R m Λ [cshellEx P j e x] := by
  obtain ⟨hsh, hsub, hd⟩ := hS x
  refine GeoCG.cons (img (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2))) (by rw [hk]; exact hsh)
    (hsub.trans hext) (hΛ (img_mono hsub (smin_mem hsh.ne))) (by rw [hk]; exact hd)
    (.offd (geoC_mono (h.ord _) (img_mono (I1RPAcc.book_sub_tBook _ _ _)))) ?_ .nil
  refine geoCC_of_forall fun e' he' => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he'
  exact geoC_mono (h.atom _) (img_mono (Y.st.part.phys_mono (atom_sub_tBook (List.get_mem _ _))))

/-- **A word** of accepted shells under its creation note. -/
theorem geo_word (hS : ShHyp R P j Y) (h : InvE e R) {m : Note L} (hk : m.k = Y.st.k)
    {c : ℝ} {s : CEx L} {n : ℕ} (w : Fin n → Weak.AccIx P Y.st)
    (hext : ∀ k, Y.st.part.phys (Weak.tBook Y.st (w k).1.1 (w k).1.2) ⊆ m.ext) {Λ : Finset ℤ}
    (hΛ : ∀ k, img (Y.st.part.phys (Weak.tBook Y.st (w k).1.1 (w k).1.2)) ⊆ Λ)
    (hs : GeoC R Λ s) :
    GeoC R Λ (.note m (.word c s n fun k => cshellEx P j e (w k))) := by
  refine GeoC.word hs (geoCG_of_forall fun e' he' => ?_)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he'
  exact geo_shell hS h hk (w k) (hext k) (hΛ k)

/-- The seed of a word, in the physical interval of the seed's booking. -/
theorem geo_seed (h : InvE e R) (s : Weak.Seed P Y.st) :
    GeoC R (img (Y.st.part.phys (Weak.sBook P Y.st s))) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact .pinch (h.ord i)
  · exact .offd (h.ord i)
  · exact .res
  · exact geoC_mono (h.ord i) (img_mono (I1RPAcc.book_sub_base Y i))

theorem tBook_sub_wBook (w : Weak.Word P Y.st) (k : Fin w.1) :
    Weak.tBook Y.st (w.2.1.2 k).1.1 (w.2.1.2 k).1.2 ⊆ Weak.wBook P Y.st w :=
  (Finset.subset_biUnion_of_mem (fun i => Weak.tBook Y.st (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)
    (Finset.mem_univ k)).trans Finset.subset_union_right

/-- **A PX word** under a creation note of extent `⊇ I(wBook)`. -/
theorem geo_cword (hS : ShHyp R P j Y) (h : InvE e R) (w : Weak.Word P Y.st) {m : Note L}
    (hk : m.k = Y.st.k) (hext : Y.st.part.phys (Weak.wBook P Y.st w) ⊆ m.ext) :
    GeoC R (img (Y.st.part.phys (Weak.wBook P Y.st w))) (.note m (cwordEx P j e w)) :=
  geo_word hS h hk w.2.1.2 (fun k => (Y.st.part.phys_mono (tBook_sub_wBook w k)).trans hext)
    (fun k => img_mono (Y.st.part.phys_mono (tBook_sub_wBook w k)))
    (geoC_mono (geo_seed h _) (img_mono (Y.st.part.phys_mono Finset.subset_union_left)))

/-- **The pass keeps the invariant.** -/
theorem inv_pass (hS : ShHyp R P j Y) (h : InvE e R) : InvE (e.pass P j) R := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w)
    · exact .note (h.ord i.1)
    · exact geo_cword hS h w.1 rfl subset_rfl
  · rintro ((q | i | w | w) | z)
    · exact .note (h.pend q)
    · exact .note .res
    · exact geo_cword hS h w.1 rfl subset_rfl
    · refine geo_word hS h rfl w.shells (fun k => ?_) (fun k => ?_) ?_
      · exact Y.st.part.phys_mono (((Finset.subset_biUnion_of_mem
          (fun i => Weak.tBook Y.st (w.shells i).1.1 (w.shells i).1.2) (Finset.mem_univ k))).trans
            Finset.subset_union_right)
      · exact img_mono (Y.st.part.phys_mono (((Finset.subset_biUnion_of_mem
          (fun i => Weak.tBook Y.st (w.shells i).1.1 (w.shells i).1.2) (Finset.mem_univ k))).trans
            Finset.subset_union_right))
      · exact geoC_mono (h.pend _) (img_mono (Y.st.part.phys_mono Finset.subset_union_left))
    · refine geo_word hS h rfl z.shells (fun k => ?_) (fun k => ?_) .res
      · exact Y.st.part.phys_mono (((Finset.subset_biUnion_of_mem
          (fun i => Weak.tBook Y.st (z.shells i).1.1 (z.shells i).1.2) (Finset.mem_univ k))).trans
            Finset.subset_union_right)
      · exact img_mono (Y.st.part.phys_mono (((Finset.subset_biUnion_of_mem
          (fun i => Weak.tBook Y.st (z.shells i).1.1 (z.shells i).1.2) (Finset.mem_univ k))).trans
            Finset.subset_union_right))
  · rintro (a | i)
    · exact .note (h.atom a)
    · exact .note (.pinch (h.ord i.1))

end Pass

section Step
variable {Z : GState L} {e : CExP Z}

/-- **The gated step keeps the invariant** (bookings are rebooked onto the coarser partition). -/
theorem inv_step (g : GData Z) (h : InvE e R) : InvE (e.step g) R := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | q)
    · exact .note (.conj (geoC_mono (h.ord i) (img_mono (Z.st.part.phys_subset_rebook _ _))))
    · exact .note (.conj (geoC_mono (h.pend q.1) (img_mono (Z.st.part.phys_subset_rebook _ _))))
  · intro q
    exact .note (.conj (geoC_mono (h.pend q.1) (img_mono (Z.st.part.phys_subset_rebook _ _))))
  · rintro (a | τ)
    · exact .note (geoC_mono (h.atom a.1) (img_mono (Z.st.part.phys_subset_rebook _ _)))
    · exact .note .leaf

end Step

/-- **The run invariant**: if every state of the run satisfies `ShHyp` at its run index, every
expression of every state satisfies `InvE`. -/
theorem inv_texCW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg)
    (hS : ∀ j, ShHyp R P j (runStW P par D gate Y0 R0 j).1) :
    ∀ j, InvE (texCW P par D gate Y0 R0 j) R
  | 0 => inv_start Y0
  | j + 1 => inv_step _ (inv_pass (hS j) (inv_texCW P par D gate Y0 R0 hS j))

end Inv

/-! ## 6. The paid mass of a shell of a selected principal -/

/-- `p_t < b_k + 2 a_k` for every shell of a selected principal (as `QUBxGeo.tGrade_lt`, without
asking the principal to be short). -/
theorem tGrade_lt_sel (P : Params) {X : State L} (hP : P.Valid) (hW : J4 P X) {i : X.ord.idx}
    (hi : i ∈ Weak.sel P X) {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    Weak.tGrade P X i t < P.b X.k + 2 * P.a X.k := by
  obtain ⟨hlo, hhi⟩ := QUBxTreeRun.mem_sel P hi
  have hres := Weak.reset_le_grade P X hP hlo
  have hconn : ∀ j ∈ t.conns, (X.atom j).grade < P.a X.k := by
    intro j hj
    obtain ⟨hp, -⟩ := (I1RPShell.mem_conn X i j).1 (PX.conns_mem ht hj)
    obtain ⟨p, x, α, I0, hk⟩ := hp
    have := hW.pos j p x α I0 hk
    simpa [Atom.grade, hk] using this
  have hlen := ShellIx.conns_length t
  have hsum : (t.conns.map fun j => (X.atom j).grade).sum + 1 ≤ 2 * P.a X.k := by
    generalize t.conns = l at hconn hlen
    match l, hconn, hlen with
    | [], _, _ => simp; have := hP.one_le_a0; have := hP.a_mono.monotone (Nat.zero_le X.k); omega
    | [j], h, _ => simp; have := h j (by simp); omega
    | [j, j'], h, _ => simp; have := h j (by simp); have := h j' (by simp); omega
    | _ :: _ :: _ :: _, _, h => simp at h
  unfold Weak.tGrade
  omega

/-! ## 7. At `F3` -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem F3_Cph (γ : ℝ) (ω : Disorder) : ((QXFinal3.F3 P q).Pr γ ω).Cph = 183 := rfl
theorem F3_a (γ : ℝ) (ω : Disorder) : ((QXFinal3.F3 P q).Pr γ ω).a = QPConstEx.aT := rfl
theorem F3_Pa (γ : ℝ) : ((QXFinal3.F3 P q).P γ).a = QPConstEx.aT := rfl
theorem F3_par : (QXFinal3.F3 P q).par = QPConstEx.parT := rfl
theorem F3_Cinv : (QXFinal3.F3 P q).bp.Cinv = 210 := rfl
theorem F3_Kcmp : (QXFinal3.F3 P q).bp.Kcmp = 12145 := rfl

/-- **The shell booking at `F3`**: a shell `t ∈ acc(i)` of a selected principal of the state after
`j` steps (clock `k = j + 1`) has `|I(Σ_t)| ≤ C_ph p_t < 183 (a_{k+1} + 2 a_k) < 2^{16 + k}`. -/
theorem tBook_card_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    (hi : i ∈ Weak.sel ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L j))
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (ht : t ∈ Weak.acc ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L j) i) :
    ((St (QXFinal3.F3 P q) γ ω L j).part.phys
      (Weak.tBook (St (QXFinal3.F3 P q) γ ω L j) i t)).card ≤
        2 ^ (16 + (St (QXFinal3.F3 P q) γ ω L j).k) := by
  have h := QXFinal.legal_X _ hγ
  have hX := QUWt.wf_runAt h hω L j
  have hP : ((QXFinal3.F3 P q).Pr γ ω).Valid := SH.withRq_valid (QXFinal3.F3 P q).bp h.valid
  obtain ⟨hsh, hacc⟩ := Finset.mem_filter.1 ht
  set k := (St (QXFinal3.F3 P q) γ ω L j).k
  have hg : Weak.tGrade ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L j) i t <
      QPConstEx.aT (k + 1) + 2 * QPConstEx.aT k := tGrade_lt_sel _ hP hX.j4 hi hsh
  have hacc' : ((St (QXFinal3.F3 P q) γ ω L j).part.phys
      (Weak.tBook (St (QXFinal3.F3 P q) γ ω L j) i t)).card ≤
        183 * Weak.tGrade ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L j) i t := by
    have : (((St (QXFinal3.F3 P q) γ ω L j).part.phys
        (Weak.tBook (St (QXFinal3.F3 P q) γ ω L j) i t)).card : ℝ) ≤
          183 * (Weak.tGrade ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L j) i t : ℝ) := by
      have hacc2 := hacc
      unfold Weak.Accepted at hacc2
      rwa [F3_Cph] at hacc2
    exact_mod_cast this
  have h1 := aT_le_pow (k + 1)
  have h2 := aT_le_pow k
  have e1 : 2 ^ (16 + k) = 2 ^ 8 * 2 ^ (k + 8) := by rw [← pow_add]; ring_nf
  have e2 : 2 ^ (k + 1 + 6) = 2 * 2 ^ (k + 6) := by rw [pow_succ]; ring_nf
  have e3 : 2 ^ (k + 8) = 4 * 2 ^ (k + 6) := by
    rw [show k + 8 = (k + 6) + 2 from rfl, pow_add]; ring
  rw [e1, e3]
  rw [e2] at h1
  omega

/-- **`ShHyp` at every state of the `F3` run**, at the scale `R c = 2^{ρ + c}`, `ρ ≥ 16`. -/
theorem shHyp_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L : ℕ) {ρ : ℕ} (hρ : 16 ≤ ρ) (j : ℕ) :
    ShHyp (Rρ ρ) ((QXFinal3.F3 P q).Pr γ ω) j ((QXFinal3.F3 P q).runAt γ ω L j).1 := by
  intro x
  have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hω L j
  have hb := QPBXTCRows.book_of_wf hX
  have hk : (St (QXFinal3.F3 P q) γ ω L j).k = j + 1 := QPKeys.clock (QXFinal3.F3 P q) γ ω L j
  have hNR : 2 ^ (16 + (St (QXFinal3.F3 P q) γ ω L j).k) ≤
      Rρ ρ (St (QXFinal3.F3 P q) γ ω L j).k := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨f1, f2, -, f4⟩ := shell_facts ((QXFinal3.F3 P q).Pr γ ω) j _ (hb.ord x.1.1) hb.pos
    (QUBxTreeRun.accIx_shells _ x) (R := Rρ ρ) (k := (St (QXFinal3.F3 P q) γ ω L j).k)
    (by show j ≤ _; omega)
    (tBook_card_F3 hγ hω L j (QUBxTreeRun.accIx_sel _ x) (QUBxTreeRun.accIx_mem _ x).2) hNR
  refine ⟨f1, f2, fun z hz => (f4 z hz).trans_le ?_⟩
  exact_mod_cast hNR

/-- The root shell's facts at `F3` (window, container, distance) under `CapFail`. -/
theorem root_facts {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {ρ : ℕ} (hρ : 16 ≤ ρ) (L : ℕ)
    (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) :
    ShOK (Rρ ρ) (j + 1) (sigR (P := P) (q := q) γ L ω j i t) ∧
      (St (QXFinal3.F3 P q) γ ω L j).part.phys ((St (QXFinal3.F3 P q) γ ω L j).ord.entry i).book ⊆
        (sigR (P := P) (q := q) γ L ω j i t).S ∧
      (St (QXFinal3.F3 P q) γ ω L j).part.phys ((St (QXFinal3.F3 P q) γ ω L j).ord.entry i).book ⊆
        (St (QXFinal3.F3 P q) γ ω L j).part.phys (Weak.tBook (St (QXFinal3.F3 P q) γ ω L j) i t) ∧
      ∀ z ∈ img ((St (QXFinal3.F3 P q) γ ω L j).part.phys
        (Weak.tBook (St (QXFinal3.F3 P q) γ ω L j) i t)),
        |z - smin (sigR (P := P) (q := q) γ L ω j i t).S| < 2 ^ (16 + (j + 1)) := by
  have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hf.1 L j
  have hb := QPBXTCRows.book_of_wf hX
  have hk : (St (QXFinal3.F3 P q) γ ω L j).k = j + 1 := QPKeys.clock (QXFinal3.F3 P q) γ ω L j
  have ht := hf.2.2.2.2.1
  have hcard := tBook_card_F3 hγ hf.1 L j hf.2.2.1 ht
  rw [hk] at hcard
  have hNR : 2 ^ (16 + (j + 1)) ≤ Rρ ρ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨f1, -, f3, f4⟩ := shell_facts ((QXFinal3.F3 P q).Pr γ ω) j _ (hb.ord i) hb.pos
    (Finset.mem_filter.1 ht).1 (R := Rρ ρ) (k := j + 1) (by omega) hcard hNR
  exact ⟨f1, f3, I1RPAcc.book_sub_tBook _ _ _, fun z hz => by exact_mod_cast f4 z hz⟩

/-- **`RootWinStmt` at `F3`**, every `ρ ≥ 16`. -/
theorem rootWin_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {ρ : ℕ} (hρ : 16 ≤ ρ) :
    RootWinStmt (P := P) (q := q) (Rρ ρ) γ := fun L ω j i t hf =>
  (root_facts hγ hρ L ω j i t hf).1.hull

/-- **`GeoRunStmt` at `F3`**, every `ρ ≥ 16`: the container is the physical interval of the root
principal's booking. -/
theorem geoRun_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {ρ : ℕ} (hρ : 16 ≤ ρ) :
    GeoRunStmt (P := P) (q := q) (Rρ ρ) γ := by
  intro L ω j i t hf
  obtain ⟨-, -, f3, f4⟩ := root_facts hγ hρ L ω j i t hf
  refine ⟨img ((St (QXFinal3.F3 P q) γ ω L j).part.phys
    ((St (QXFinal3.F3 P q) γ ω L j).ord.entry i).book), fun z hz => ?_, ?_⟩
  · have h1 := f4 z (img_mono f3 hz)
    have h2 : ((2 ^ (16 + (j + 1)) : ℕ) : ℤ) ≤ (Rρ ρ (j + 1) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    push_cast at h1 h2
    exact lt_of_lt_of_le h1 h2
  · exact (inv_texCW _ _ _ _ _ _ (shHyp_F3 hγ hf.1 L hρ) j).ord i

/-- The arithmetic of the root offset. -/
theorem off_arith {s y clo chi : ℤ} {len h0 A j R : ℕ} (hy0 : 0 ≤ y)
    (hdy : |y - s| < ((2 ^ (16 + (j + 1)) : ℕ) : ℤ)) (hc1 : clo ≤ y) (hc2 : y ≤ chi)
    (hlen : (len : ℤ) = chi - clo + 1) (hlenN : len ≤ 210 * A) (hh0 : h0 ≤ 17655 * A)
    (hA : A ≤ 2 ^ (j + 7)) (hR : 2 ^ (j + 22) ≤ R) :
    |s - (max (clo - ((h0 + 1 : ℕ) : ℤ)) 0 - 1 + 1)| < R := by
  have hT : 0 < 2 ^ (j + 7) := by positivity
  have e1 : 2 ^ (j + 22) = 2 ^ 15 * 2 ^ (j + 7) := by rw [← pow_add]; ring_nf
  have e2 : 2 ^ (16 + (j + 1)) = 2 ^ 10 * 2 ^ (j + 7) := by rw [← pow_add]; ring_nf
  rw [e2] at hdy
  rw [e1] at hR
  set T := 2 ^ (j + 7)
  rw [abs_lt] at hdy ⊢
  push_cast at hdy ⊢
  have hmx1 : max (clo - ((h0 : ℤ) + 1)) 0 ≤ y := max_le (by omega) hy0
  have hmx2 : clo - ((h0 : ℤ) + 1) ≤ max (clo - ((h0 : ℤ) + 1)) 0 := le_max_left _ _
  have hlenZ : (len : ℤ) ≤ 210 * A := by exact_mod_cast hlenN
  have hh0Z : (h0 : ℤ) ≤ 17655 * A := by exact_mod_cast hh0
  have hAZ : (A : ℤ) ≤ T := by exact_mod_cast hA
  have hRZ : (2 ^ 15 * T : ℕ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hTZ : (0 : ℤ) < T := by exact_mod_cast hT
  push_cast at hRZ
  constructor <;> omega

/-- **`RootOffStmt` at `F3`**, every `ρ ≥ 21`: with `y` the principal's anchor,
`lo e + 1 = max(lo I_g − h_k − 1, 0) ≤ y`, `y − min σ.S < |I(Σ_t)| < 2^{17+j}`, and
`min σ.S − (lo e + 1) ≤ |I_g| + h_k ≤ (210 + 17655) a_{j+1} < 2^{22+j}`. -/
theorem rootOff_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {ρ : ℕ} (hρ : 21 ≤ ρ) :
    RootOffStmt (P := P) (q := q) (Rρ ρ) γ := by
  intro L ω j i t hf
  obtain ⟨hsh, hbS, hbT, hd⟩ := root_facts hγ (by omega : 16 ≤ ρ) L ω j i t hf
  have h := QXFinal.legal_X _ hγ
  have hX := QUWt.wf_runAt h hf.1 L j
  have hb := QPBXTCRows.book_of_wf hX
  have hk : (St (QXFinal3.F3 P q) γ ω L j).k = j + 1 := QPKeys.clock (QXFinal3.F3 P q) γ ω L j
  set y := ((St (QXFinal3.F3 P q) γ ω L j).ord.entry i).anchor with hydef
  have hy : y ∈ (St (QXFinal3.F3 P q) γ ω L j).part.phys
      ((St (QXFinal3.F3 P q) γ ω L j).ord.entry i).book := hb.anchor i
  have hctx := QUGCbBase.phys_sub_ctxG ((QXFinal3.F3 P q).Pr γ ω)
    ((QXFinal3.F3 P q).runAt γ ω L j).2 i hy
  have hlen := QPCBox.ctx_run h hf.1 j i hf.2.2.1
  have hreach := QPCBox.reach_le_par (QXFinal3.F3 P q).bp ((QXFinal3.F3 P q).Pr γ ω)
    (QXFinal3.F3 P q).par (fun _ => rfl) (St (QXFinal3.F3 P q) γ ω L j).k
  have hkey := QULeftMech.key_lo (QXFinal3.F3 P q) γ ω L j i
  have hdy := hd _ (img_mono hbT (mem_img'.2 ⟨y, hy, rfl⟩))
  set C := ctxG ((QXFinal3.F3 P q).Pr γ ω) ((QXFinal3.F3 P q).runAt γ ω L j).2
    (St (QXFinal3.F3 P q) γ ω L j) i with hC
  set h0 := reach (QXFinal3.F3 P q).bp ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L j).k
    with hh0
  -- the numbers
  set A := QPConstEx.aT (j + 1) with hA
  have hApow : A ≤ 2 ^ (j + 7) := aT_le_pow (j + 1)
  have hlenN : C.len ≤ 210 * A := by
    have e : ((QXFinal3.F3 P q).P γ).a (j + 1) = A := rfl
    rw [e, F3_par] at hlen
    have h' : (C.len : ℝ) ≤ 210 * A := by
      have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      have : 4 / 3 * (3 * QPConstEx.parT.qp + 24 + QPConstEx.parT.G / QPConstEx.parT.qm) ≤
          (210 : ℝ) := by
        show 4 / 3 * (3 * (19 / 10 : ℝ) + 24 + 216 / (17 / 10)) ≤ 210
        norm_num
      exact hlen.trans (mul_le_mul_of_nonneg_right this hA0)
    exact_mod_cast h'
  have hreachN : h0 ≤ 17655 * A := by
    rw [hk, F3_par, F3_Cinv, F3_Kcmp] at hreach
    have e : QPConstEx.parT.a (j + 1) = A := rfl
    rw [e] at hreach
    have hq : QPConstEx.parT.qm = 17 / 10 := rfl
    rw [hq] at hreach
    have h' : (h0 : ℝ) ≤ 17655 * A := by
      have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      norm_num at hreach
      linarith
    exact_mod_cast h'
  have hClen : ((C.len : ℕ) : ℤ) = C.hi - C.lo + 1 := by
    have := C.le
    unfold PP.Iv.len
    omega
  have hRpow : 2 ^ (j + 22) ≤ Rρ ρ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hkey]
  exact off_arith (Nat.cast_nonneg _) hdy hctx.1 hctx.2 hClen hlenN hreachN hApow hRpow

/-! ## 8. Headlines: BITS-RUN at `YRuleF3CO`, no residual -/

/-- The scale of the geometry at `F3`: `ρ = 21`, `R c = 2^{21 + c}`. -/
def ρF3 : ℕ := 21

/-- **The three geometric statements at `F3`**, scale `ρ = 21`. -/
theorem geo_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    RootWinStmt (P := P) (q := q) (Rρ ρF3) γ ∧ RootOffStmt (P := P) (q := q) (Rρ ρF3) γ ∧
      GeoRunStmt (P := P) (q := q) (Rρ ρF3) γ :=
  ⟨rootWin_F3 hγ (by decide), rootOff_F3 hγ le_rfl, geoRun_F3 hγ (by decide)⟩

/-- **BITS-RUN at `YRuleF3CO`, every `Kb ≥ 7217`, every `γ` in range, no residual.** -/
theorem bitsRun_F3O (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ) {Kb : ℝ} (hKb : 7217 ≤ Kb) :
    BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kb :=
  bitsRun_F3O_geo γ hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ (2 / 3)) ρF3
    (by decide) (geo_F3 hγ).1 (geo_F3 hγ).2.1 (geo_F3 hγ).2.2 hKb

/-- **BITS-RUN at `45000`**, every `q`, as a field over the range. -/
theorem bitsRun_F3O_45000_all :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 45000 :=
  fun γ hγ => bitsRun_F3O γ hγ (by norm_num)

end F3

/-- **The field `hBR` of `QPBXLab.bx_nowLab`** (`qStar`, `45000`), no residual. -/
theorem bitsRun_F3O_45000 (P : DisorderLaw) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 45000 :=
  bitsRun_F3O_45000_all

end QPBXBitsInv

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

section
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

section
-- Preserve the common admissibility parameter in these four projection lemmas.
set_option linter.unusedSectionVars false

theorem QPBXBitsInv.F3_Cphg (γ : ℝ) (ω : Disorder) : ((QXFinal3.F3g Crec P q).Pr γ ω).Cph = 183 := rfl

theorem QPBXBitsInv.F3_parg : (QXFinal3.F3g Crec P q).par = QPConstEx.parT := rfl

theorem QPBXBitsInv.F3_Cinvg : (QXFinal3.F3g Crec P q).bp.Cinv = 210 := rfl

theorem QPBXBitsInv.F3_Kcmpg : (QXFinal3.F3g Crec P q).bp.Kcmp = 12145 := rfl

end

theorem QPBXBitsInv.tBook_card_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx}
    (hi : i ∈ Weak.sel ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L j))
    {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (ht : t ∈ Weak.acc ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L j) i) :
    ((St (QXFinal3.F3g Crec P q) γ ω L j).part.phys
      (Weak.tBook (St (QXFinal3.F3g Crec P q) γ ω L j) i t)).card ≤
        2 ^ (16 + (St (QXFinal3.F3g Crec P q) γ ω L j).k) := by
  have h := QXFinal.legal_X _ hγ
  have hX := QUWt.wf_runAt h hω L j
  have hP : ((QXFinal3.F3g Crec P q).Pr γ ω).Valid := SH.withRq_valid (QXFinal3.F3g Crec P q).bp h.valid
  obtain ⟨hsh, hacc⟩ := Finset.mem_filter.1 ht
  set k := (St (QXFinal3.F3g Crec P q) γ ω L j).k
  have hg : Weak.tGrade ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L j) i t <
      QPConstEx.aT (k + 1) + 2 * QPConstEx.aT k := tGrade_lt_sel _ hP hX.j4 hi hsh
  have hacc' : ((St (QXFinal3.F3g Crec P q) γ ω L j).part.phys
      (Weak.tBook (St (QXFinal3.F3g Crec P q) γ ω L j) i t)).card ≤
        183 * Weak.tGrade ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L j) i t := by
    have : (((St (QXFinal3.F3g Crec P q) γ ω L j).part.phys
        (Weak.tBook (St (QXFinal3.F3g Crec P q) γ ω L j) i t)).card : ℝ) ≤
          183 * (Weak.tGrade ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L j) i t : ℝ) := by
      have hacc2 := hacc
      unfold Weak.Accepted at hacc2
      rwa [(F3_Cphg (Crec := Crec))] at hacc2
    exact_mod_cast this
  have h1 := aT_le_pow (k + 1)
  have h2 := aT_le_pow k
  have e1 : 2 ^ (16 + k) = 2 ^ 8 * 2 ^ (k + 8) := by rw [← pow_add]; ring_nf
  have e2 : 2 ^ (k + 1 + 6) = 2 * 2 ^ (k + 6) := by rw [pow_succ]; ring_nf
  have e3 : 2 ^ (k + 8) = 4 * 2 ^ (k + 6) := by
    rw [show k + 8 = (k + 6) + 2 from rfl, pow_add]; ring
  rw [e1, e3]
  rw [e2] at h1
  omega

theorem QPBXBitsInv.shHyp_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L : ℕ) {ρ : ℕ} (hρ : 16 ≤ ρ) (j : ℕ) :
    ShHyp (Rρ ρ) ((QXFinal3.F3g Crec P q).Pr γ ω) j ((QXFinal3.F3g Crec P q).runAt γ ω L j).1 := by
  intro x
  have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hω L j
  have hb := QPBXTCRows.book_of_wf hX
  have hk : (St (QXFinal3.F3g Crec P q) γ ω L j).k = j + 1 := QPKeys.clock (QXFinal3.F3g Crec P q) γ ω L j
  have hNR : 2 ^ (16 + (St (QXFinal3.F3g Crec P q) γ ω L j).k) ≤
      Rρ ρ (St (QXFinal3.F3g Crec P q) γ ω L j).k := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨f1, f2, -, f4⟩ := shell_facts ((QXFinal3.F3g Crec P q).Pr γ ω) j _ (hb.ord x.1.1) hb.pos
    (QUBxTreeRun.accIx_shells _ x) (R := Rρ ρ) (k := (St (QXFinal3.F3g Crec P q) γ ω L j).k)
    (by show j ≤ _; omega)
    (tBook_card_F3g hγ hω L j (QUBxTreeRun.accIx_sel _ x) (QUBxTreeRun.accIx_mem _ x).2) hNR
  refine ⟨f1, f2, fun z hz => (f4 z hz).trans_le ?_⟩
  exact_mod_cast hNR

theorem QPBXBitsInv.root_factsg {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ρ : ℕ} (hρ : 16 ≤ ρ) (L : ℕ)
    (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) :
    ShOK (Rρ ρ) (j + 1) (sigRg Crec (P := P) (q := q) γ L ω j i t) ∧
      (St (QXFinal3.F3g Crec P q) γ ω L j).part.phys ((St (QXFinal3.F3g Crec P q) γ ω L j).ord.entry i).book ⊆
        (sigRg Crec (P := P) (q := q) γ L ω j i t).S ∧
      (St (QXFinal3.F3g Crec P q) γ ω L j).part.phys ((St (QXFinal3.F3g Crec P q) γ ω L j).ord.entry i).book ⊆
        (St (QXFinal3.F3g Crec P q) γ ω L j).part.phys (Weak.tBook (St (QXFinal3.F3g Crec P q) γ ω L j) i t) ∧
      ∀ z ∈ img ((St (QXFinal3.F3g Crec P q) γ ω L j).part.phys
        (Weak.tBook (St (QXFinal3.F3g Crec P q) γ ω L j) i t)),
        |z - smin (sigRg Crec (P := P) (q := q) γ L ω j i t).S| < 2 ^ (16 + (j + 1)) := by
  have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hf.1 L j
  have hb := QPBXTCRows.book_of_wf hX
  have hk : (St (QXFinal3.F3g Crec P q) γ ω L j).k = j + 1 := QPKeys.clock (QXFinal3.F3g Crec P q) γ ω L j
  have ht := hf.2.2.2.2.1
  have hcard := tBook_card_F3g hγ hf.1 L j hf.2.2.1 ht
  rw [hk] at hcard
  have hNR : 2 ^ (16 + (j + 1)) ≤ Rρ ρ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨f1, -, f3, f4⟩ := shell_facts ((QXFinal3.F3g Crec P q).Pr γ ω) j _ (hb.ord i) hb.pos
    (Finset.mem_filter.1 ht).1 (R := Rρ ρ) (k := j + 1) (by omega) hcard hNR
  exact ⟨f1, f3, I1RPAcc.book_sub_tBook _ _ _, fun z hz => by exact_mod_cast f4 z hz⟩

theorem QPBXBitsInv.rootWin_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ρ : ℕ} (hρ : 16 ≤ ρ) :
    RootWinStmtg Crec (P := P) (q := q) (Rρ ρ) γ := fun L ω j i t hf =>
  (root_factsg hγ hρ L ω j i t hf).1.hull

theorem QPBXBitsInv.geoRun_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ρ : ℕ} (hρ : 16 ≤ ρ) :
    GeoRunStmtg Crec (P := P) (q := q) (Rρ ρ) γ := by
  intro L ω j i t hf
  obtain ⟨-, -, f3, f4⟩ := root_factsg hγ hρ L ω j i t hf
  refine ⟨img ((St (QXFinal3.F3g Crec P q) γ ω L j).part.phys
    ((St (QXFinal3.F3g Crec P q) γ ω L j).ord.entry i).book), fun z hz => ?_, ?_⟩
  · have h1 := f4 z (img_mono f3 hz)
    have h2 : ((2 ^ (16 + (j + 1)) : ℕ) : ℤ) ≤ (Rρ ρ (j + 1) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    push_cast at h1 h2
    exact lt_of_lt_of_le h1 h2
  · exact (inv_texCW _ _ _ _ _ _ (shHyp_F3g hγ hf.1 L hρ) j).ord i

theorem QPBXBitsInv.rootOff_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ρ : ℕ} (hρ : 21 ≤ ρ) :
    RootOffStmtg Crec (P := P) (q := q) (Rρ ρ) γ := by
  intro L ω j i t hf
  obtain ⟨hsh, hbS, hbT, hd⟩ := root_factsg hγ (by omega : 16 ≤ ρ) L ω j i t hf
  have h := QXFinal.legal_X _ hγ
  have hX := QUWt.wf_runAt h hf.1 L j
  have hb := QPBXTCRows.book_of_wf hX
  have hk : (St (QXFinal3.F3g Crec P q) γ ω L j).k = j + 1 := QPKeys.clock (QXFinal3.F3g Crec P q) γ ω L j
  set y := ((St (QXFinal3.F3g Crec P q) γ ω L j).ord.entry i).anchor with hydef
  have hy : y ∈ (St (QXFinal3.F3g Crec P q) γ ω L j).part.phys
      ((St (QXFinal3.F3g Crec P q) γ ω L j).ord.entry i).book := hb.anchor i
  have hctx := QUGCbBase.phys_sub_ctxG ((QXFinal3.F3g Crec P q).Pr γ ω)
    ((QXFinal3.F3g Crec P q).runAt γ ω L j).2 i hy
  have hlen := QPCBox.ctx_run h hf.1 j i hf.2.2.1
  have hreach := QPCBox.reach_le_par (QXFinal3.F3g Crec P q).bp ((QXFinal3.F3g Crec P q).Pr γ ω)
    (QXFinal3.F3g Crec P q).par (fun _ => rfl) (St (QXFinal3.F3g Crec P q) γ ω L j).k
  have hkey := QULeftMech.key_lo (QXFinal3.F3g Crec P q) γ ω L j i
  have hdy := hd _ (img_mono hbT (mem_img'.2 ⟨y, hy, rfl⟩))
  set C := ctxG ((QXFinal3.F3g Crec P q).Pr γ ω) ((QXFinal3.F3g Crec P q).runAt γ ω L j).2
    (St (QXFinal3.F3g Crec P q) γ ω L j) i with hC
  set h0 := reach (QXFinal3.F3g Crec P q).bp ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L j).k
    with hh0
  -- the numbers
  set A := QPConstEx.aT (j + 1) with hA
  have hApow : A ≤ 2 ^ (j + 7) := aT_le_pow (j + 1)
  have hlenN : C.len ≤ 210 * A := by
    have e : ((QXFinal3.F3g Crec P q).P γ).a (j + 1) = A := rfl
    rw [e, (F3_parg (Crec := Crec))] at hlen
    have h' : (C.len : ℝ) ≤ 210 * A := by
      have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      have : 4 / 3 * (3 * QPConstEx.parT.qp + 24 + QPConstEx.parT.G / QPConstEx.parT.qm) ≤
          (210 : ℝ) := by
        show 4 / 3 * (3 * (19 / 10 : ℝ) + 24 + 216 / (17 / 10)) ≤ 210
        norm_num
      exact hlen.trans (mul_le_mul_of_nonneg_right this hA0)
    exact_mod_cast h'
  have hreachN : h0 ≤ 17655 * A := by
    rw [hk, (F3_parg (Crec := Crec)), (F3_Cinvg (Crec := Crec)), (F3_Kcmpg (Crec := Crec))] at hreach
    have e : QPConstEx.parT.a (j + 1) = A := rfl
    rw [e] at hreach
    have hq : QPConstEx.parT.qm = 17 / 10 := rfl
    rw [hq] at hreach
    have h' : (h0 : ℝ) ≤ 17655 * A := by
      have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      norm_num at hreach
      linarith
    exact_mod_cast h'
  have hClen : ((C.len : ℕ) : ℤ) = C.hi - C.lo + 1 := by
    have := C.le
    unfold PP.Iv.len
    omega
  have hRpow : 2 ^ (j + 22) ≤ Rρ ρ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hkey]
  exact off_arith (Nat.cast_nonneg _) hdy hctx.1 hctx.2 hClen hlenN hreachN hApow hRpow

theorem QPBXBitsInv.geo_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    RootWinStmtg Crec (P := P) (q := q) (Rρ ρF3) γ ∧ RootOffStmtg Crec (P := P) (q := q) (Rρ ρF3) γ ∧
      GeoRunStmtg Crec (P := P) (q := q) (Rρ ρF3) γ :=
  ⟨rootWin_F3g hγ (by decide), rootOff_F3g hγ le_rfl, geoRun_F3g hγ (by decide)⟩

theorem QPBXBitsInv.bitsRun_F3Og (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ) {Kb : ℝ} (hKb : 7217 ≤ Kb) :
    BitsRunStmtC (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ) Kb :=
  bitsRun_F3O_geog γ hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ (2 / 3)) ρF3
    (by decide) (geo_F3g hγ).1 (geo_F3g hγ).2.1 (geo_F3g hγ).2.2 hKb

end
