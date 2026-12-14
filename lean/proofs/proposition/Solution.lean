import Target

open Finset

def cw (n : ℕ) : Finset (Fin n → Fin n) := by
  classical
  exact univ.filter fun w =>
    ∀ a b : Fin n, a < b → (∃ i, w i = b) → ∃ j, w j = a

def pw (n : ℕ) : Finset (Fin n → Fin n) := by
  classical
  exact (cw n).filter fun w =>
    0 < n ∧ ∀ i j : Fin n, i.val + 1 = j.val → w i ≠ w j

variable {n : ℕ}

def Good (w : Fin n → Fin n) : Prop :=
  ∀ a b : Fin n, a < b → (∃ i, w i = b) → ∃ j, w j = a

theorem memcw (w : Fin n → Fin n) : w ∈ cw n ↔ Good w := by
  simp [cw, Good]

def Apart (p : Fin (n+1) → Fin (n+1)) : Prop :=
  ∀ i : Fin n, p i.castSucc ≠ p i.succ

theorem mempw (p : Fin (n+1) → Fin (n+1)) : p ∈ pw (n+1) ↔ Good p ∧ Apart p := by
  simp only [pw, mem_filter, memcw, Nat.succ_pos, true_and]
  apply and_congr_right
  intro _
  constructor
  · exact fun h i => h _ _ rfl
  · intro h i j e
    let t : Fin n := ⟨i.val, by omega⟩
    have h1 : t.castSucc = i := rfl
    have h2 : t.succ = j := Fin.ext e
    exact h1 ▸ h2 ▸ h t

-- A zero after the first position records a repeated letter.
def enc (w : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.induction (motive := fun _ => Fin (n+1)) 0
    (fun i prev => if (w i).succ = prev then 0 else (w i).succ)

theorem enc0 (w : Fin n → Fin n) : enc w 0 = 0 := by simp [enc]

theorem encs (w : Fin n → Fin n) (i : Fin n) :
    enc w i.succ = if (w i).succ = enc w i.castSucc then 0 else (w i).succ := by
  unfold enc
  rw [Fin.induction_succ]

theorem apartEnc (w : Fin n → Fin n) : Apart (enc w) := by
  intro i
  rw [encs]
  split
  · rename_i e
    rw [← e]
    exact Fin.succ_ne_zero _
  · exact Ne.symm ‹_›

def readPair (p : Fin (n+1) → Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  if p i.succ = 0 then p i.castSucc else p i.succ

theorem readEnc (w : Fin n → Fin n) (i : Fin n) : readPair (enc w) i = (w i).succ := by
  unfold readPair
  rw [encs]
  split <;> simp_all

theorem encInj : Function.Injective (@enc n) := by
  intro u v h
  funext i
  apply Fin.succ_injective
  rw [← readEnc, h, readEnc]

theorem occursEnc (w : Fin n → Fin n) (a : Fin n) :
    (∃ i, enc w i = a.succ) ↔ ∃ i, w i = a := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact absurd ((enc0 w).symm.trans hi).symm (Fin.succ_ne_zero _)
    | succ i =>
      rw [encs] at hi
      split at hi
      · exact absurd hi.symm (Fin.succ_ne_zero _)
      · exact ⟨i, Fin.succ_injective _ hi⟩
  · rintro ⟨i, hi⟩
    have h := readEnc w i
    rw [hi] at h
    unfold readPair at h
    split at h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

theorem goodEnc (w : Fin n → Fin n) : Good (enc w) ↔ Good w := by
  constructor
  · intro h a b hab hb
    exact (occursEnc w a).mp (h _ _ (Fin.succ_lt_succ_iff.mpr hab) ((occursEnc w b).mpr hb))
  · intro h a b hab hb
    cases a using Fin.cases with
    | zero => exact ⟨0, enc0 w⟩
    | succ a =>
      cases b using Fin.cases with
      | zero => exact absurd hab (not_lt_of_ge (Fin.zero_le _))
      | succ b => exact (occursEnc w a).mpr (h _ _ (Fin.succ_lt_succ_iff.mp hab) ((occursEnc w b).mp hb))

theorem encOnto (p : Fin (n+1) → Fin (n+1)) (hp : Apart p) (hz : p 0 = 0) :
    ∃ w, enc w = p := by
  have hn (i : Fin n) : readPair p i ≠ 0 := by
    unfold readPair
    split
    · rename_i h
      rw [← h]
      exact hp i
    · assumption
  let w := fun i => (readPair p i).pred (hn i)
  have hw (i : Fin n) : (w i).succ = readPair p i := Fin.succ_pred _ _
  refine ⟨w, ?_⟩
  funext i
  induction i using Fin.induction with
  | zero => exact (enc0 w).trans hz.symm
  | succ i ih =>
    rw [encs, ih, hw]
    unfold readPair
    by_cases h : p i.succ = 0
    · simp [h]
    · simp [h, (hp i).symm]

def alph (p : Fin n → Fin n) := univ.image p

theorem memAlph (p : Fin n → Fin n) (a : Fin n) : a ∈ alph p ↔ ∃ i, p i = a := by
  simp [alph]

def flipHead (p : Fin (n+1) → Fin (n+1)) (a : Fin (n+1)) :=
  fun i => Equiv.swap 0 a (p i)

theorem flipTwice (p : Fin (n+1) → Fin (n+1)) (a : Fin (n+1)) :
    flipHead (flipHead p a) a = p := by
  funext i
  simp [flipHead]

theorem flipAlph (p : Fin (n+1) → Fin (n+1)) (a : Fin (n+1))
    (hz : 0 ∈ alph p) (ha : a ∈ alph p) : alph (flipHead p a) = alph p := by
  have closed (b : Fin (n+1)) (hb : b ∈ alph p) : Equiv.swap 0 a b ∈ alph p := by
    by_cases h : b = 0
    · simpa [h] using ha
    by_cases g : b = a
    · subst b
      simpa using hz
    rwa [Equiv.swap_apply_of_ne_of_ne h g]
  ext b
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := (memAlph _ _).mp h
    exact closed _ ((memAlph _ _).mpr ⟨i, rfl⟩)
  · intro h
    obtain ⟨i, hi⟩ := (memAlph _ _).mp (closed b h)
    exact (memAlph _ _).mpr ⟨i, by simp [flipHead, hi]⟩

theorem flipMem {p : Fin (n+1) → Fin (n+1)} (hp : p ∈ pw (n+1))
    {a : Fin (n+1)} (ha : a ∈ alph p) : flipHead p a ∈ pw (n+1) ∧
    alph (flipHead p a) = alph p := by
  obtain ⟨hg, hs⟩ := (mempw p).mp hp
  have hz : 0 ∈ alph p := by
    apply (memAlph _ _).mpr
    rcases (Fin.zero_le (p 0)).eq_or_lt with h | h
    · exact ⟨0, h.symm⟩
    exact hg _ _ h ⟨0, rfl⟩
  have he := flipAlph p a hz ha
  refine ⟨(mempw _).mpr ⟨?_, ?_⟩, he⟩
  · intro b c hbc hc
    rw [← memAlph, he] at hc ⊢
    exact (memAlph _ _).mpr (hg b c hbc ((memAlph _ _).mp hc))
  · intro i h
    exact hs i ((Equiv.swap 0 a).injective h)

theorem primCount (n : ℕ) :
    (pw (n+1)).card = ∑ w ∈ cw n, (alph (enc w)).card := by
  rw [← card_sigma]
  symm
  apply card_bij (fun z _ => flipHead (enc z.1) z.2)
  · intro z hz
    obtain ⟨h, ha⟩ := mem_sigma.mp hz
    exact (flipMem ((mempw _).mpr ⟨(goodEnc _).mpr ((memcw _).mp h), apartEnc _⟩) ha).1
  · rintro ⟨w, a⟩ _ ⟨v, b⟩ _ h
    change flipHead (enc w) a = flipHead (enc v) b at h
    have e := congrFun h 0
    simp [flipHead, enc0] at e
    subst b
    have he := congrArg (fun q => flipHead q a) h
    simp only [flipTwice] at he
    rw [encInj he]
  · intro p hp
    obtain ⟨hq, hA⟩ := flipMem hp (a := p 0) ((memAlph _ _).mpr ⟨0, rfl⟩)
    obtain ⟨hg, hs⟩ := (mempw _).mp hq
    obtain ⟨w, hw⟩ := encOnto _ hs (by simp [flipHead])
    have hc := (memcw _).mpr ((goodEnc w).mp (hw.symm ▸ hg))
    have ha : p 0 ∈ alph (enc w) := by
      rw [hw, hA]
      exact (memAlph _ _).mpr ⟨0, rfl⟩
    refine ⟨⟨w, p 0⟩, mem_sigma.mpr ⟨hc, ha⟩, ?_⟩
    change flipHead (enc w) (p 0) = p
    rw [hw, flipTwice]

def peak (hn : 1 ≤ n) (w : Fin n → Fin n) : Fin n :=
  (alph w).max' ⟨w ⟨0, hn⟩, (memAlph _ _).mpr ⟨_, rfl⟩⟩

theorem alphIic (hn : 1 ≤ n) {w : Fin n → Fin n} (hw : Good w) :
    alph w = Iic (peak hn w) := by
  ext a
  rw [mem_Iic]
  constructor
  · exact fun h => le_max' _ _ h
  · intro h
    have hm : peak hn w ∈ alph w := max'_mem _ _
    rcases h.eq_or_lt with e | e
    · exact e.symm ▸ hm
    exact (memAlph _ _).mpr (hw _ _ e ((memAlph _ _).mp hm))

theorem boundLetter (hn : 1 ≤ n) (w : Fin n → Fin n) (i : Fin n) :
    (w i).val ≤ (peak hn w).val :=
  le_max' (alph w) (w i) ((memAlph _ _).mpr ⟨i, rfl⟩)

theorem encCard (hn : 1 ≤ n) {w : Fin n → Fin n} (hw : Good w) :
    (alph (enc w)).card = (peak hn w).val + 2 := by
  have h : alph (enc w) = Iic (peak hn w).succ := by
    ext a
    cases a using Fin.cases with
    | zero => simp [memAlph, show ∃ i, enc w i = 0 from ⟨0, enc0 w⟩]
    | succ a =>
      rw [memAlph, occursEnc, ← memAlph, alphIic hn hw, mem_Iic, mem_Iic]
      exact Fin.succ_le_succ_iff.symm
  rw [h, Fin.card_Iic]
  rfl

def mirror (hn : 1 ≤ n) (w : Fin n → Fin n) (i : Fin n) : Fin n :=
  ⟨(peak hn w).val - (w i).val, by have := (peak hn w).isLt; omega⟩

theorem mirrorAlph (hn : 1 ≤ n) {w : Fin n → Fin n} (hw : Good w) :
    alph (mirror hn w) = alph w := by
  ext a
  rw [memAlph, alphIic hn hw, mem_Iic]
  constructor
  · rintro ⟨i, rfl⟩
    exact Nat.sub_le _ _
  · intro ha
    let b : Fin n := ⟨(peak hn w).val - a.val, by have := (peak hn w).isLt; omega⟩
    have hb : b ∈ alph w := by
      rw [alphIic hn hw, mem_Iic]
      exact Nat.sub_le _ _
    obtain ⟨i, hi⟩ := (memAlph _ _).mp hb
    refine ⟨i, Fin.ext ?_⟩
    simp only [mirror, hi, b]
    omega

theorem mirrorGood (hn : 1 ≤ n) {w : Fin n → Fin n} (hw : Good w) :
    Good (mirror hn w) := by
  intro a b hab hb
  rw [← memAlph, mirrorAlph hn hw] at hb ⊢
  exact (memAlph _ _).mpr (hw _ _ hab ((memAlph _ _).mp hb))

theorem mirrorTwice (hn : 1 ≤ n) {w : Fin n → Fin n} (hw : Good w) :
    mirror hn (mirror hn w) = w := by
  have e : peak hn (mirror hn w) = peak hn w := by
    unfold peak
    congr 1
    exact mirrorAlph hn hw
  funext i
  apply Fin.ext
  simp only [mirror, e]
  have := boundLetter hn w i
  omega

def weight (w : Fin n → Fin n) := ∑ i, ((w i).val + 1)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n hn
  change n * (pw (n+1)).card = 2 * ∑ w ∈ cw n, weight w
  have he : (∑ w ∈ cw n, weight (mirror hn w)) = ∑ w ∈ cw n, weight w := by
    apply sum_bij (fun w _ => mirror hn w)
    · exact fun w hw => (memcw _).mpr (mirrorGood hn ((memcw _).mp hw))
    · intro u hu v hv h
      have hh := congrArg (mirror hn) h
      rwa [mirrorTwice hn ((memcw _).mp hu), mirrorTwice hn ((memcw _).mp hv)] at hh
    · intro w hw
      have g := (memcw _).mp hw
      exact ⟨_, (memcw _).mpr (mirrorGood hn g), mirrorTwice hn g⟩
    · intros; rfl
  rw [primCount, mul_sum, two_mul]
  conv_rhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  rw [encCard hn ((memcw _).mp hw), weight, weight, ← sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, ((peak hn w).val + 2) := by simp
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have := boundLetter hn w i
      simp only [mirror]
      omega
