# Misère Cram: what is already published

Two separate searches on 1 January 2027. Both found no published misère value for 5x8, 4x10 or 4x11.

## First search (1 January 2027)

Question: the misère Grundy value (Conway's g-, value 0 = second player wins) of
the 5x8 Cram board, and of 5x9, 6x7, 6x8, 6x9.

### Sources checked (all on 1 Jan 2027)

| Source | URL | Finding |
|---|---|---|
| Wikipedia, "Cram (game)" | https://en.wikipedia.org/wiki/Cram_(game) | Misère table: 5x8, 5x9, 6x7, 6x8, 6x9 are "?". Text: misère known to 3x15, 4x9, 5x7, 6x6 (Schneider 2009; Lemoine-Viennot 2010/11). |
| Lemoine-Viennot records page (Glop) | http://sprouts.tuxfamily.org/wiki/doku.php?id=records | Misère table ends at 3x15, 4x9, 5x7 and 6x6 (Glop, March 2011). No 5x8 misère entry. Normal 5x8 = 1 (Glop 2010). |
| Lemoine, Viennot, "Nimbers are inevitable" | https://arxiv.org/abs/1011.5841 | 26 Nov 2010. PDF read: normal play only; footnote 1 says its algorithms cannot be applied to misère. Cram section (6.2) gives normal values only (5x8 = 1). No misère values. |
| Schneider's results sheet (linked from github.com/martinschneider/juvavum, repo pushed 2025-12-12) | https://docs.google.com/spreadsheets/d/1QFaqaRN4wdvPGEEx9gDphZzy8yk3d-RP9WAN8shMqsU (public sheet, tab "Cram") | Misère column filled to 3x15, 4x9, 5x7, 6x6 only; 3x16-3x20, 4x10, 4x11, 5x8-5x11, 6x7-6x10, 7x7-7x9 misère cells are EMPTY. Juvavum tabs updated to 2026, Cram misère not. |
| arXiv API | https://export.arxiv.org/api/query?search_query=all:cram+AND+all:misere | 0 results. "abs:cram AND abs:game": 2 results (2010 paper above; a 2022 winner-determination paper). |
| GitHub repo search "cram misere", "misère cram", "cram impartial" | gh search | beling/impartial-games (pushed 2026-09-10): README says normal play only, misère "planned". sen-ltd/cram (2026-10-20): normal play only. DavidSReich/StellarCram (2015): a game app. |
| GitHub code search "misere cram" | gh search code | Only a CGSuite test (aaron-siegel/cgsuite, GameGridTest.scala) on a tiny board. beling/glop changelog: "Misere games: computation of the outcome with RCT" (the Glop program, last push 2021-10-30). |
| Zenodo | https://zenodo.org/api/records?q=cram+misere | API blocked (HTTP 403 "unusual traffic"); not checked directly. WebSearch site:zenodo.org returned no Zenodo pages. |
| Tracker banks (gh search code) | elder-plinius/V3R1T4S known-unknowns/graphs-games-automata/cram-open-nimbers.md | Lists misère 5x8, 5x9, 6x7, 6x8, 6x9 as open (status checked 2026-10-30); no claim of a solution. lefttosolve2/open-math-agents: no Cram entry. |
| Web search (extended) "misère Cram 5x8 solved"; "misère quotient Cram ... Plambeck Siegel" | - | No claim of a 5x8 misère value. Plambeck-Siegel (arXiv math/0609825) is theory; no Cram board values. |
| Siegel, *Combinatorial Game Theory* (AMS 2013) | book | Not opened (no copy here). Wikipedia and the Glop page are newer than the book and still show "?". |

### Verdict

5x8 misère Cram is open as far as these sources show (last published progress:
Glop, March 2011). Also open: misère 3x16 to 3x20, 4x10 (40 cells, same as 5x8 but narrower), 4x11.
Scoop risk: no sign of anyone working on misère Cram. Zenodo not checked (403).

### Published misère values to reproduce (Schneider sheet = Glop page)

3x3 1, 3x4 0, 3x5 0, 3x6 1, 3x7 0, 3x8 0, 3x9 1, 3x10 0, 3x11 0, 3x12 1,
3x13 0, 3x14 0, 3x15 1; 4x4 0, 4x5 0, 4x6 0, 4x7 1, 4x8 1, 4x9 1;
5x5 2, 5x6 1, 5x7 1; 6x6 1; 2x(2n+1) 0, 2x2n 1.

Normal-play nimbers (same sources): 3x3 0, 3x4 1, 3x5 1, 3x6 4, 3x7 1, 3x8 3,
3x9 1, 3x10 2, 3x11 0, 3x12 1, 3x13 2, 3x14 3, 3x15 1, 3x16 4, 3x17 0, 3x18 1,
3x19 0, 3x20 2; 4x5 2, 4x7 3, 4x9 1, 4x10 0, 4x11 1; 5x5 0, 5x6 2, 5x7 1,
5x8 1, 5x9 1, 5x10 2, 5x11 0; 6x7 5, 6x9 1; 7x7 1, 7x8 3, 7x9 1; even x even 0.

## Second search, by the agent that wrote solver B (1 January 2027)

Definition used by every source below: the misère Grundy value of G is the unique n with G + *n a
second-player win (a loss for the player to move) in misère play (Conway, ONAG).

### Bottom line

- 5x8: none found.
- 4x10: none found.
- 4x11: none found.
- 5x9, 6x7, 4x12 and larger: none found.

The largest published misère values are still those on the Lemoine-Viennot (Glop) records page:
4x7 = 1, 4x8 = 1, 4x9 = 1, 5x6 = 1, 5x7 = 1, 6x6 = 1 (all Glop, 2011-03-06), plus 3xn up to 3x15.
Several later sources (Wikipedia en/fr, a Nov 2026 "known unknowns" list on GitHub, Beling's README)
all say 5x8, 5x9, 6x7, 6x8 and 6x9 are still "?" and that no misère solver beyond Glop exists.

### Sources, one by one

1. Glop records page, live: https://sprouts.tuxfamily.org/wiki/doku.php?id=records
   Opened (curl, HTTP 200; WebFetch timed out). Section "Misère Cram", "Larger boards" table, verbatim
   values: 4x4 0 (Schneider 2009), 4x5 0 (Schneider 2009), 4x6 0 (46 positions, Schneider 2009),
   4x7 1 (498, Glop 2011-03-06), 4x8 1 (3793, Glop 2011-03-06), 4x9 1 (9803, Glop 2011-03-06),
   5x5 2 (Schneider 2009), 5x6 1 (423, Glop 2011-03-06), 5x7 1 (6064, Glop 2011-03-06),
   6x6 1 (24742, Glop 2011-03-06). 3xn table: 3x3 1, 3x4 0, 3x5 0, 3x6 1, 3x7 0, 3x8 0, 3x9 1,
   3x10 0, 3x11 0, 3x12 1, 3x13 0, 3x14 0, 3x15 1 (3x13-3x15 Glop 2011-03-06/08). Page conjectures
   period 3 for 3xn. No entry for 5x8, 4x10, 4x11, 5x9, 6x7. (Normal-play table on the same page goes
   to 5x9 = 1, 6x7 = 5, 7x7 = 1, dated 2013; not misère.)
   Web archive copy (web.archive.org snapshot 2026-09-09) and the CDX listing: HTTP 429 (rate limit),
   not needed since the live page opened.
2. Zenodo API https://zenodo.org/api/records?q=cram and ?q=%22misere%20cram%22: HTTP 403 ("restricted
   due to unusual traffic") both times. Not opened.
3. Siegel, Combinatorial Game Theory (AMS GSM 146): Google Books ids VUVrAAAAQBAJ (2013) and
   _ELsEAAAQBAJ (later printing). Search inside the book redirects to a Google captcha page; not
   opened. The Books feed API gave only an index snippet (lists CROSSCRAM, p. 7; no Cram table seen).
   googleapis Books API: HTTP 429.
4. CGSuite: https://www.cgsuite.org/ opened (front page only, no Cram values). GitHub code search
   needs sign-in (not done). github.com/cgsuite/cgsuite search page: 404. Nothing found.
5. miseregames.org (Plambeck/Siegel): front page and solutions.htm opened; the word "Cram" does not
   occur in either.
6. arXiv papers, PDFs opened and searched for "Cram": Plambeck-Siegel "Misère quotients for impartial
   games" (math/0609825) 0 hits; its supplementary material (0705.2404) 0; Plambeck "Taming the wild"
   (math/0501315) 0; Plambeck "Advances in losing" (math/0603027) 0; Siegel "Misère games and misère
   quotients" (math/0612616) 0; "Finite cardinalities of misère quotients" (2603.18244) 0.
   arXiv full search for Cram with math.CO or "impartial": only 1011.5841.
7. Lemoine-Viennot "Nimbers are inevitable", arXiv 1011.5841: opened. Normal play only; says the
   methods "apply only to ... normal version". Gives normal 4x7, 4x9, 5x6, 5x8 nimbers, 5x9 and 7x7
   outcomes, 6x7 > 3. No misère values.
8. Viennot thesis https://pepite-depot.univ-lille.fr/LIBRE/EDSPI/2011/50376-2011-Viennot.pdf:
   downloaded (1,554,229 B, HTTP 200) but the text layer uses an old TeX font encoding and extracts as
   garbage, so its misère section could not be read. HAL copy (hal.science/tel-00839388): blocked by
   an anti-bot challenge page. The thesis (2011) predates the records page's last misère entries
   (2011-03) or matches them; the records page is kept by the same authors.
9. Schneider, "Das Spiel Juvavum" (2009), http://www.mschneider.cc/papers/masterthesis.pdf: the domain
   now returns an HTML page, not the PDF. Not opened. Per Wikipedia and the records page its misère
   reach is 3x9, 4x6, 5x5.
10. OEIS: search "cram" gives 5 hits, none about the game (Cramér-related). "misere cram" and
    "cram grundy": no results.
11. Wikipedia en (via mirrors in search results) and fr "Jeu de Cram": misère table 4x4..4x9 =
    0 0 0 1 1 1; 5x5..5x9 = 2 1 1 ? ?; 6x6..6x9 = 1 ? ? ?. Same data as source 1.
12. Later work 2011-2026 found in web searches:
    - Uiterwijk, "Solving Cram using Combinatorial Game Theory" (ACG 2019, publ. 2020): normal play
      (3x21 win, 5x11 loss). No misère.
    - Beling, github.com/beling/impartial-games (README, updated 2026-11): normal play only,
      "support for misère games is planned".
    - Burke, Dailly, Oijid, WALCOM 2026 (Arc-Kayles): cites the Glop records page; no new values.
    - combinatorial-game-theory.com essays "Cram" and "Cram with the last move losing" (Dec 2026):
      misère genus for boards up to 20 squares only (3x6 and 4x5 wild). Too small to matter.
    - github.com/elder-plinius/V3R1T4S known-unknowns/cram-open-nimbers.md (updated 2026-11-27):
      lists misère 5x8, 5x9, 6x7, 6x8, 6x9 as open, "status checked 2026-10-30".
    - Steere, "Cram is PSPACE-complete from a given position" (Dec 2026): normal play, no values.
    - Winning Ways vol. 3 has a "Misère Cram" passage (Books snippet only); small positions, not
      these boards.

### Not opened (summary)
Zenodo (403), Siegel book inside-search (Google captcha), Google Books API (429), Wayback (429),
HAL thesis page (anti-bot), Schneider thesis (dead link), Viennot thesis text (unreadable encoding).

### Addendum: DataCite API (indexes Zenodo DOIs; Zenodo itself gave 403)
- https://api.datacite.org/dois?query=cram%20misere : 0 records.
- ?query=mis%C3%A8re%20cram : 0. ?query=cram%20grundy : 0. ?query=cram%20game%20domino : 0.
- ?query=cram%20impartial : 1 record, 10.48550/arxiv.1011.5841 (Nimbers are inevitable; normal play only).
Bottom line stays: no published misère value for 5x8, 4x10, 4x11 in the sources opened. Siegel's 2013 book
and the misère section of Viennot's thesis remain unread (open gaps), so this is "none found", not "none exists".

## Third check: Viennot's thesis (1 January 2027)

Simon Viennot, "Programme modulaire pour la résolution des jeux combinatoires", PhD thesis, Université Lille 1,
November 2011 (HAL tel-00839388; PDF at https://pepite-depot.univ-lille.fr/LIBRE/EDSPI/2011/50376-2011-Viennot.pdf).
The PDF's text uses old font codes; it was decoded and searched. Section 7.9, "Calculs en version misère" (pp. 124-125):
- Table 7.5, misère 3xn for n = 3..15: 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1 (period 3 conjectured).
- Table 7.6, misère, both sides 4 or more: 4x4..4x9 = 0, 0, 0, 1, 1, 1; 5x5 = 2, 5x6 = 1, 5x7 = 1; 6x6 = 1. Nothing larger.
- 6x7 appears only for normal play (nimber greater than 3).
All of these match our solvers. A web search limited to zenodo.org found no misère Cram record.
Still unread: Siegel, Combinatorial Game Theory (AMS 2013).
