# Scope of the historical record

The [approach map](../Approaches.md) is a retrospective account of the search. The public tables expose topics, cross-references and fingerprints of the original mathematical records. The [benchmark tasks](../README.md) are new, self-contained problems derived from that search.

## Inventory

* [Ledger](ledger.tsv) contains all 249 numbered rows and four diagnostic rows, D1–D4, of the archived ledger. Each row has a new short subject and a primary approach code A01–A27. The source fingerprint is SHA-256 of the original UTF-8 row without its line ending. A historical row can include an incomplete proposal, a correction, or a later qualification. Inclusion certifies none of those claims.
* [Workstreams](workstreams.tsv) indexes the 1,031 immediate research directories in the snapshot, including reviews, coordination and work on restricted versions of the question. The topic key is the original directory label. It can include an old conjecture or a goal. The identifier is the ordinal after sorting by that label. No inference about chronology follows from the ordinal.
* A ledger cross-reference is a literal occurrence of a topic key with an underscore as a complete token. There are matches for 229 rows. A dash means no such literal match. A mention may be a comparison or a review. The cross-reference does not assign authorship.

The 30 November idea map, the later ledger and the final paper have different dates and scopes. The 27 headings come from the historical map. The assignment of a primary subject to each row and the commentary on later outcomes were prepared for this release.

## Attribution

The author reports developing the ideas with OpenAI Astra and Anthropic Claude Fable 5 and 5.2, using several versions of Opus, Gemini Carbon and Gemini Neon, and groups of Astra, Opus and Neon agents. Fable also helped with the literature. OpenAI Codex contributed to the formalization, exposition, literature checks and verification. The [paper](../../paper/paper.pdf) contains the full acknowledgment.

The table below counts labels, not agents. The names in the left column were inferred only from explicit prefixes, with the variants listed in [the indexing code](check_originals.py). A prefix may denote a contributor, a reviewer, an imported result or a local naming convention. It cannot identify an exact model version or training state.

| Directory prefix label | Workstreams |
|---|---:|
| Astra | 197 |
| Gemini | 130 |
| Fable | 48 |
| Opus | 43 |
| Claude | 35 |
| ChatGPT-Pro | 29 |
| Carbon | 22 |
| Codex | 4 |
| ChatGPT | 2 |
| Unassigned | 521 |
| **Total** | **1,031** |

Neon appears in the author's account. The directory prefixes do not isolate a separate Neon count. The carbon and Gemini labels remain distinct in the inventory. The archive does not contain comparable sampling budgets, full version records and independent trials for all systems. Model rankings and success rates cannot be inferred from these counts.

## Fingerprints and access

For each workstream the inventory counts selected Markdown and LaTeX files and selected Python, Lean and SMT files directly in that directory. It gives one representative file digest when available. The indexing code prefers a mathematical report, proof, note or results document, then other notes, then code. The 31 dashes in the sample column mean that no eligible direct file was present. There may be nested material. A fingerprint covers that file alone.

| Historical source | SHA-256 |
|---|---|
| 30 November idea map | `f4da63167d073bc7f0e29cbe7b93748acfe22f0f3639f084648abd92831b0c5d` |
| Numbered ledger | `d8ad15e1ebb8279fb3463f7d60f73db26756b3d93755753046451f1089b4c1c9` |

The public package contains the edited summaries and metadata. It omits private correspondence, working transcripts, access details, raw session logs and unpublished working files. The fingerprints identify the source snapshot for a custodian with access to it. They do not let a third party reconstruct or independently authenticate a missing source. The proof and all public benchmark checks are included and can be run without the archive.

A custodian can run `python3 transparency/archive/check_originals.py RESEARCH_DIRECTORY` from the repository root to rebuild both tables in temporary storage and compare them. The code reuses the published human-readable topic assignments. It verifies the file-derived columns independently.
