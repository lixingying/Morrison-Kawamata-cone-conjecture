"""Check each abstract against its own mathematical conclusions.

The links point only from mathematical results to the summary. They never
enter the argument graph, the decision journal or a mathematical version.
"""
import datetime
import hashlib

import articles
import frontmatter
from Papers.manuscripts import require

SUPPORT = {
    "main": ("Pairs-R", "25.7", "24.2", "25.6", "R.2", "R.10", "R.11"),
    "S": ("S.1", "S.2", "S.7", "S.11"),
    "Q": ("Q.1", "Q.2", "Q.4", "Q.5", "Q.6", "Q.7"),
}


def inspect(texts, review, parse, root=articles.REGISTER):
    """Report display changes separately from text and support changes.

    The caller has already checked the complete printing manifest. Compare
    each summary with its own Git-versioned note, never with the last build.
    """
    result = {}
    for paper, keys in SUPPORT.items():
        text = texts[paper]
        front = frontmatter.split(text)
        source = hashlib.sha256(front.abstract.encode()).hexdigest()
        # A new decision on a result or on any premise expires its comparison.
        versions = {k: (review.version[k], review.history.previous(k)) for k in keys}
        support = articles.digest("summary-v1", paper, versions)
        template = dict(paper=paper, abstract_sha256=source, support_sha256=support,
                        date="", reviewer="", outcome="", checks=dict.fromkeys(keys, ""))
        path = root / f"Abstract-{paper}.json"
        missing = [k for k in keys if review.state[k] != "passed"]
        if missing:
            status = "blocked"
        elif not path.exists():
            status = "pending"
        else:
            try:
                note = parse(path.read_text(encoding="utf-8"))
                require(set(note) == set(template) and note["paper"] == paper and
                        isinstance(note["checks"], dict) and note["checks"].keys() == versions.keys(),
                        "Wrong comparison scope")
                datetime.date.fromisoformat(note["date"])
                require(note["outcome"] in ("aligned", "revise")
                        and all(isinstance(s, str) and s.strip()
                                for s in (note["reviewer"], *note["checks"].values())),
                        "Incomplete abstract comparison")
                if note["abstract_sha256"] != source:
                    status = "abstract-changed"
                elif note["support_sha256"] != support:
                    status = "support-changed"
                else:
                    status = note["outcome"]
            except (ValueError, TypeError):
                status = "invalid"
        result[paper] = dict(status=status, template=template, blocked_by=missing,
                             display=articles.digest("display-v1", paper, front.display))
    return result


def rows(report):
    yield ("paper", "display_sha256", "abstract_state", "abstract_sha256",
           "support_sha256", "results", "blocked_by")
    for paper, info in report.items():
        template = info["template"]
        yield (paper, info["display"], info["status"], template["abstract_sha256"],
               template["support_sha256"], " ".join(template["checks"]), " ".join(info["blocked_by"]))


def summary(report):
    return "Abstract comparisons: " + ", ".join(f"{p} {r['status']}" for p, r in report.items()) + "."


def check(report):
    require(all(r["status"] == "aligned" for r in report.values()),
            summary(report) + " Compare each flagged abstract with its results. "
            "Use --abstract-template PAPER for a blank comparison.")
