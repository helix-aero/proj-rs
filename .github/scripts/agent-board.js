// Rebuilds the pinned "Tableau des agents" issue: one Mermaid graph of the agent issues by stage.
const STAGES = [
  ['agent:spec', 'Spec en cours'],
  ['agent:spec-a-relire', 'Spec à relire'],
  ['agent:go', 'Implémentation'],
  ['agent:pr-prete', 'PR prête'],
  ['agent:bloque', 'Bloqué'],
];
const BOARD_LABEL = 'agent:tableau';
const TITLE = 'Tableau des agents';

function stageOf(issue) {
  const names = issue.labels.map((l) => (typeof l === 'string' ? l : l.name));
  for (let i = STAGES.length - 1; i >= 0; i--) {
    if (names.includes(STAGES[i][0])) return i;
  }
  return -1;
}

function quote(text) {
  return text.replace(/["\[\]{}()<>#]/g, ' ').slice(0, 48);
}

function render(issues, prs, runUrl, metrics) {
  const lines = ['```mermaid', 'flowchart LR'];
  STAGES.forEach(([, label], i) => {
    lines.push(`  subgraph S${i}["${label}"]`);
    const here = issues.filter((it) => stageOf(it) === i);
    if (here.length === 0) lines.push(`    E${i}[" "]:::empty`);
    for (const it of here) {
      const pr = prs.get(it.number);
      const suffix = pr ? ` · PR ${pr.number}` : '';
      lines.push(`    I${it.number}["${it.number} ${quote(it.title)}${suffix}"]`);
    }
    lines.push('  end');
  });
  lines.push('  S0 --> S1 --> S2 --> S3');
  lines.push('  S2 -.-> S4');
  lines.push('  classDef empty fill:none,stroke:none');
  lines.push('```');
  lines.push('');
  lines.push('| Issue | Étape | PR |');
  lines.push('|---|---|---|');
  for (const it of issues) {
    const s = stageOf(it);
    if (s < 0) continue;
    const pr = prs.get(it.number);
    lines.push(`| #${it.number} ${it.title.replace(/\|/g, '/')} | ${STAGES[s][1]} | ${pr ? `#${pr.number}` : ''} |`);
  }
  if (metrics) {
    const pct = (n) => (metrics.merged ? `${Math.round((100 * n) / metrics.merged)} %` : 'n/a');
    lines.push('');
    lines.push('### Mesures, 30 derniers jours');
    lines.push('');
    lines.push('| PR d\'agents fusionnées | Vertes du premier coup | Reverts |');
    lines.push('|---|---|---|');
    lines.push(`| ${metrics.merged} | ${metrics.firstTry} (${pct(metrics.firstTry)}) | ${metrics.reverted} (${pct(metrics.reverted)}) |`);
  }
  lines.push('');
  lines.push(`Mis à jour par ${runUrl}. Généré, ne pas éditer.`);
  return lines.join('\n');
}

async function measure(github, owner, repo) {
  const since = new Date(Date.now() - 30 * 24 * 3600 * 1000);
  const closed = await github.paginate(github.rest.pulls.list, {
    owner, repo, state: 'closed', sort: 'updated', direction: 'desc', per_page: 100,
  });
  const merged = closed.filter(
    (pr) => pr.merged_at && new Date(pr.merged_at) >= since && /^claude\/issue-\d+-/.test(pr.head.ref),
  );
  let firstTry = 0;
  for (const pr of merged) {
    const comments = await github.paginate(github.rest.issues.listComments, {
      owner, repo, issue_number: pr.number, per_page: 100,
    });
    const proofs = comments.filter((c) => c.body.startsWith('## Preuve automatique'));
    if (proofs.length === 1 && proofs[0].body.includes('preuve tenue')) firstTry += 1;
  }
  const commits = await github.paginate(github.rest.repos.listCommits, {
    owner, repo, since: since.toISOString(), per_page: 100,
  });
  const reverted = merged.filter((pr) =>
    commits.some((c) => c.commit.message.startsWith('Revert') && c.commit.message.includes(`#${pr.number}`)),
  ).length;
  return { merged: merged.length, firstTry, reverted };
}

module.exports = async ({ github, context }) => {
  const { owner, repo } = context.repo;
  const issues = (
    await github.paginate(github.rest.issues.listForRepo, { owner, repo, state: 'open', per_page: 100 })
  ).filter((it) => !it.pull_request && stageOf(it) >= 0);
  const prs = new Map();
  const open = await github.paginate(github.rest.pulls.list, { owner, repo, state: 'open', per_page: 100 });
  for (const pr of open) {
    const m = /^claude\/issue-(\d+)-/.exec(pr.head.ref);
    if (m) prs.set(Number(m[1]), pr);
  }
  const runUrl = `${context.serverUrl}/${owner}/${repo}/actions/runs/${context.runId}`;
  const body = render(issues, prs, runUrl, await measure(github, owner, repo));
  const boards = await github.rest.issues.listForRepo({ owner, repo, labels: BOARD_LABEL, state: 'open' });
  if (boards.data.length > 0) {
    await github.rest.issues.update({ owner, repo, issue_number: boards.data[0].number, body });
  } else {
    await github.rest.issues.create({ owner, repo, title: TITLE, body, labels: [BOARD_LABEL] });
  }
};

module.exports.render = render;
module.exports.measure = measure;
module.exports.STAGES = STAGES;
